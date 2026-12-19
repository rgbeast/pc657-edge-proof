"""Link completed kernel modules to the exact target, exposing every missing piece."""
from pathlib import Path
import re
import subprocess
import sys

families = [
    ('shared','diagonal','EdgeShared',10),
    ('single','one-diagonal','EdgeSingle',5),
    ('center','center','EdgeCenter',10),
    ('layers','layers','EdgeLayerR',50),
    ('hybrid','hybrid','EdgeHybridP',50),
]

def generate(family,arg):
    return subprocess.check_output([sys.executable,f'research/generate_{family}.py',arg],text=True)

def available(folder,module):
    for sub in (folder,'pc657'):
        base=Path('.lake')/sub/module
        log=base.with_suffix('.log')
        if sub=='pc657':
            log=Path('.lake')/(module+'.log')
        if base.with_suffix('.olean').is_file() and log.is_file() and "depends on axioms: [propext, Classical.choice, Quot.sound]" in log.read_text():
            return True
    return False

def main():
    imports=['EdgeHybridTarget']
    bodies=[]
    targets=[]
    for family,folder,prefix,size in families:
        source=generate(family,'all')
        modules=re.findall(r'^public import ('+prefix+r'[0-9_]+)$',source,re.M)
        ns=source.split('namespace ')[1].splitlines()[0]
        header=source[source.index('namespace '):source.index('theorem ')]
        goal=source.split('theorem verified : ')[1].split(' :=')[0]
        proof=source.split(' = true := by\n',1)[1].split('theorem verified')[0].split('end PC000657')[0]
        missing=[]
        count=0
        for module in modules:
            part=generate(family,module[len(prefix):])
            entries=re.findall(r'^theorem (slab\d+|p\d+_\d+) : (.+? = true) := by$',part,re.M)
            assert entries
            count+=len(entries)
            if available(folder,module):
                imports.append(module)
            else:
                missing.extend(entries)
        assert count==size
        print(f'{family}: {size-len(missing)}/{size} pieces imported',file=sys.stderr)
        blocks=[header]
        if missing:
            blocks.append('structure Pending : Prop where')
            blocks.extend(f'  {name} : {prop}' for name,prop in missing)
            blocks.append(f'theorem close (pending : Pending) : {goal} := by')
        else:
            blocks.append(f'theorem close : {goal} := by')
        blocks.extend(f'  have {name} := pending.{name}' for name,_ in missing)
        if family=='layers':
            blocks.append('  apply reduced_sound')
        blocks.extend([proof,'end '+ns])
        bodies.extend(blocks)
        targets.append((ns,family,bool(missing)))
    decl=Path('Challenge.lean').read_text().split('open PC000657 in\ntheorem fiveColorStrongSpatialMixing :')[1]
    statement=decl.rstrip().removesuffix(' := by sorry')
    assert 'sorry' not in statement and statement+' :=' in Path('EdgeHybridTarget.lean').read_text()
    print('module')
    for module in imports:
        print('public import',module)
    print('@[expose] public section')
    print(*bodies,sep='\n')
    print('open PC000657 in\ntheorem pc657_of_pending')
    for ns,family,pending in targets:
        if pending:
            print(f'    (h_{family} : {ns}.Pending)')
    print('    :'+statement+' :=')
    print('  PC000657.Edge.Refined.hybrid_target')
    for ns,family,pending in targets:
        print(f'    ({ns}.close h_{family})' if pending else f'    {ns}.close')
    print('#print axioms pc657_of_pending')

if __name__=='__main__':
    main()
