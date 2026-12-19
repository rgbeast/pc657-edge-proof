"""Collect the exact Lean source closure after both final checks have passed."""
from hashlib import sha256
from pathlib import Path
import re
import zipfile

paths = [Path('.lake')/d for d in ('diagonal','pc657','one-diagonal','center','hybrid','layers','intrinsic')]
order = []
data = {}

def require(value, msg):
    if not value:
        raise ValueError(msg)

def collect(module):
    if module.startswith('Mathlib.') or module in order:
        return
    require(re.fullmatch(r'[A-Za-z0-9_]+',module),module)
    root = next((p for p in paths if (p/(module+'.olean')).is_file()),None)
    require(root, 'Missing proof module '+module)
    name = module+'.lean'
    src = root/name
    if not src.is_file():
        src = Path(name)
    text = src.read_text()
    require(not re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx|unsafe)\b',text),name)
    for line in text.splitlines():
        if re.match(r'^(?:public )?import ',line):
            dep = re.fullmatch(r'(?:public )?import ([\w.]+)\s*',line)
            require(dep, line)
            collect(dep[1])
    order.append(module)
    data[name] = src.read_bytes()

def build():
    collect('EdgeFinal')
    primary = len(order)
    collect('EdgeWalkFinal')
    challenge = Path('Challenge.lean').read_text()
    definitions = challenge.split('namespace PC000657',1)[1].split('end PC000657',1)[0]
    require('namespace PC000657'+definitions in data['Solution.lean'].decode(),'Challenge definitions differ')
    target = challenge.split('open PC000657 in\n',1)[1].rstrip().removesuffix(' := by sorry')
    require(target+' :=' in data['EdgeFinal.lean'].decode(),'Challenge statement differs')
    data['statement.txt'] = ('namespace PC000657'+definitions+'end PC000657\n\nopen PC000657 in\n'+target+'\n').encode()
    data['modules.txt'] = ('\n'.join(order)+'\n').encode()
    data['lean_env.sh'] = Path('lean_env.sh').read_bytes()
    for module, folder in [('EdgeFinal','pc657'),('EdgeWalkFinal','intrinsic')]:
        report = Path('.lake',folder,module+'.log').read_text()
        for decl in re.findall(r'^#print axioms (.+)$',data[module+'.lean'].decode(),re.M):
            require(f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]" in report.splitlines(),decl)
        data[module+'.log'] = report.encode()
    data['build.sh'] = Path('research/replay_kernel.sh').read_bytes()
    data['README.md'] = Path('research/kernel_readme.md').read_bytes()
    data['SHA256SUMS'] = ''.join(f'{sha256(b).hexdigest()}  {n}\n' for n,b in sorted(data.items())).encode()
    archive = Path('PC657-kernel.zip')
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED) as out:
        for name, blob in sorted(data.items()):
            out.writestr(zipfile.ZipInfo('PC657-kernel/'+name),blob,compress_type=zipfile.ZIP_DEFLATED)
    with zipfile.ZipFile(archive) as z:
        require(z.testzip() is None,'Bad zip')
        for name, blob in data.items():
            require(z.read('PC657-kernel/'+name)==blob,name)
    print('Primary modules',primary,'total modules',len(order),'archive entries',len(data))
    print(sha256(archive.read_bytes()).hexdigest(),archive)

if __name__=='__main__':
    build()
