"""Split the original Lean proof into importable, restartable submodules."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

from generate_wing import wings, masks, codes, digit, ordered
from wing_work import label


def work(z, b, y):
    # Used only for grouping. Even a group with estimated cost zero is checked.
    right = label(z, b)
    q, r, s = (1024*digit(z,b,i) + 32*digit(y,0,i) for i in (2,3,4))
    return sum(label(x,a) <= right and q+digit(x,a,2) >= r+digit(x,a,3) >= s+digit(x,a,4)
               for x in wings for a in masks)


def split(h, z, source, limit=1800):
    """Move whole middle proofs to separate files. Keep every declaration."""
    name = f'EdgeWing{h}Z{z}'
    ns = f'PC000657.Edge.Wing.Run{h}'
    header, tail = source.split('theorem ', 1)
    body, footer = ('theorem '+tail).split('end '+ns, 1)
    pieces = re.split(r'(?=^theorem )', body, flags=re.M)[1:]
    groups, pending, main = [], [], []
    for p in pieces:
        key = p.split()[1]
        if key.startswith('x'):
            pending.append(p)
        elif key.startswith('m') and pending:
            _, b, y = map(int, key[1:].split('_'))
            groups.append((work(z,b,y),key,''.join(pending)+p))
            pending.clear()
        else:
            assert not pending
            main.append(p)
    assert not pending
    expected = {f'm{z}_{b}_{y}' for b in masks for y in codes(1,h-2) if ordered(z,b,y)}
    assert {g[1] for g in groups} == expected and len(groups) == len(expected)
    total = sum(g[0] for g in groups)
    if total <= limit:
        return [(name,total,source)]
    batches = []
    for group in sorted(groups, key=lambda g: (-g[0],g[1])):
        assert group[0] <= limit
        for batch in batches:
            if sum(g[0] for g in batch) + group[0] <= limit:
                batch.append(group)
                break
        else:
            batches.append([group])
    parts = []
    imports = ''
    for i,batch in enumerate(batches):
        sub = name+'Part'+str(i)
        imports += 'public import '+sub+'\n'
        text = header+''.join(g[2] for g in batch)+f'end {ns}\n#print axioms {ns}.'+batch[-1][1]+'\n'
        parts.append((sub,sum(g[0] for g in batch),text))
    result = source.replace('module\n','module\n'+imports,1).split('theorem ',1)[0]
    parts.append((name,0,result+''.join(main)+'end '+ns+footer))
    declarations = lambda text: re.findall(r'^theorem [\s\S]*?(?=^theorem |^end )', text, re.M)
    assert sorted(declarations(source)) == sorted(d for _,_,t in parts for d in declarations(t))
    return parts


def fingerprint():
    digest = sha256(subprocess.check_output(['lean','--version']))
    digest.update(os.environ['LEAN_PATH'].encode())
    for file in sorted(Path('.lake/pc657').glob('*.olean*')):
        if file.name.startswith(('EdgeShared7.', 'EdgeFinal.')):
            continue
        digest.update(file.name.encode())
        digest.update(sha256(file.read_bytes()).digest())
    return digest.digest()


def build(out, name, code, token, resume):
    def path(ext):
        return out/(name+ext)
    stamp = path('.sha256')
    files = [path(ext) for ext in ('.lean','.log','.olean','.olean.private','.olean.server')]
    def signature():
        d = sha256(token+code.encode())
        for file in files:
            d.update(sha256(file.read_bytes()).digest())
        return d.hexdigest()
    if resume and stamp.exists() and all(p.is_file() for p in files) and stamp.read_text()==signature():
        print('Reusing',name,flush=True)
        return
    stamp.write_text('')
    path('.lean').write_text(code)
    with path('.log').open('w') as log:
        ret = subprocess.run(['lean','-j1','-DwarningAsError=true','--root='+str(out),
                              '-o',path('.olean'),path('.lean')], stdout=log, stderr=subprocess.STDOUT)
    report = path('.log').read_text()
    target = code.rsplit('#print axioms ',1)[1].strip()
    if ret.returncode or f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in report.splitlines():
        print(report[:3000],file=sys.stderr)
        raise SystemExit(1)
    stamp.write_text(signature())
    print(report.strip(),flush=True)


if __name__ == '__main__':
    h,z = map(int,sys.argv[1:])
    assert h in (2,3) and z in wings
    src = subprocess.check_output([sys.executable,'research/generate_wing.py',str(h),str(z)],text=True)
    parts = split(h,z,src)
    token = fingerprint() if len(parts)>1 else b''
    for name,n,code in parts:
        print('Checking',name,'rows',n,flush=True)
        build(Path('.lake/wing'), name, code, token,
              name != f'EdgeWing{h}Z{z}' and os.environ.get('PC657_FRESH') != '1')
