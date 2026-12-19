"""Record or resume trusted local arithmetic builds. Never use an untrusted cache."""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile
import sys

from partial_kernel import families, generate

lake = Path('.lake')
base = lake/'pc657'
files = ('.olean', '.olean.private', '.olean.server', '.ir')
axioms = 'depends on axioms: [propext, Classical.choice, Quot.sound]'

def digest(paths, prefix=b''):
    h = sha256(prefix)
    for path in paths:
        h.update(str(path).encode()+b'\0'+sha256(path.read_bytes()).digest())
    return h.digest()

def foundation():
    # The disjoint arithmetic and partial modules change during a run.
    deps = [p for p in sorted(base.glob('*.olean')) if Path(p.stem+'.lean').exists()
            and p.stem not in ('EdgeFinal', 'EdgePending') and not re.fullmatch(r'EdgeShared\d+', p.stem)]
    if base/'EdgeHybridTarget.olean' not in deps:
        sys.exit('Run check_refined.sh first')
    paths = [Path(p.stem+'.lean') for p in deps]
    paths.extend(f for p in deps for f in (p.with_suffix(ext) for ext in files) if f.exists())
    version = subprocess.check_output(['lean','--version'])
    return digest(paths, version + os.environ['LEAN_PATH'].encode())

def stamp(folder, module, source, deps):
    # Older direct builds have the same statements with different proof terms.
    root = lake/folder
    src, log = root/(module+'.lean'), root/(module+'.log')
    if module=='EdgeShared7' and not (root/(module+'.olean')).exists():
        root, src, log = base, Path(module+'.lean'), lake/(module+'.log')
    if not src.is_file() or not log.is_file():
        return None
    actual = src.read_text()
    if actual!=source:
        if folder not in ('diagonal','one-diagonal','center'):
            return None
        family = next(f for f,d,_,_ in families if d==folder)
        idx = re.search(r'\d+$',module)[0]
        direct = subprocess.check_output([sys.executable,'research/generate_'+family+'.py',
                                          idx,'--direct'],text=True)
        if actual!=direct:
            return None
    decl = actual.split('#print axioms ')[-1].strip()
    if log.read_text().strip()!=f"'{decl}' {axioms}":
        return None
    paths = [root/(module+ext) for ext in files]
    if not all(p.is_file() and p.stat().st_size for p in paths):
        return None
    return digest([src,log,*paths],deps+source.encode()).hex()

def run(mode, selected, only=None):
    deps = foundation()
    cache = lake/'kernel-checkpoints'
    cache.mkdir(exist_ok=True)
    for family, folder, prefix, _ in families:
        if selected and family not in selected:
            continue
        total = generate(family,'all')
        modules = re.findall(r'^public import ('+prefix+r'[0-9_]+)$',total,re.M)
        assert modules
        if only:
            if only not in modules:
                sys.exit('Unknown module '+only)
            modules=[only]
        root = lake/folder
        root.mkdir(exist_ok=True)
        env = dict(os.environ, LEAN_PATH=f'{root.resolve()}:{base.resolve()}:'+os.environ['LEAN_PATH'])
        def build(module, source):
            # A failed elaboration must not replace an older completed module.
            with tempfile.TemporaryDirectory(dir=root) as tmp:
                stage = Path(tmp)
                src = stage/(module+'.lean')
                src.write_text(source)
                log = stage/(module+'.log')
                print('Checking',module,flush=True)
                with log.open('w') as out:
                    result = subprocess.run(['lean','-j1','-DwarningAsError=true','--root='+str(stage),
                        '-o',str(src.with_suffix('.olean')),str(src)],env=env,stdout=out,stderr=subprocess.STDOUT)
                decl = source.split('#print axioms ')[-1].strip()
                if result.returncode or log.read_text().strip()!=f"'{decl}' {axioms}":
                    print(log.read_text()[:4000],file=sys.stderr)
                    sys.exit('Failed '+module)
                for path in stage.iterdir():
                    path.replace(root/path.name)
        saved = 0
        for module in modules:
            source = generate(family,module[len(prefix):])
            proof = stamp(folder,module,source,deps)
            key = cache/module
            if proof and key.is_file() and key.read_text()==proof:
                saved += 1
                continue
            if mode=='resume':
                build(module,source)
                proof = stamp(folder,module,source,deps)
                if not proof:
                    sys.exit('Incomplete build '+module)
            if proof and (mode=='resume' or (mode=='snapshot' and not key.exists())):
                key.write_text(proof)
                saved += 1
        print(f'{family} {saved}/{len(modules)} modules matched',flush=True)
        if mode=='resume' and not only:
            aggregate = re.findall(r'^public import (Edge\w+)$',total,re.M)
            assert aggregate==modules
            build(prefix.rstrip('RP')+'All',total)

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['status','snapshot','resume'])
    parser.add_argument('families',nargs='*')
    parser.add_argument('--only',help='Single module name. Skip the family combination.')
    args=parser.parse_args()
    if set(args.families)-{f for f,_,_,_ in families}:
        parser.error('Unknown family')
    if args.only and len(args.families)!=1:
        parser.error('--only requires a single family')
    run(args.mode,args.families,args.only)
