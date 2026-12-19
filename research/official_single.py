"""Flatten the verified project and merge adjacent kernel reductions for check.py."""
import re
from pathlib import Path
from zipfile import ZipFile

def merge(name,body):
    if re.fullmatch('Edge(Pair|Linked)[0-9]+',name):
        leaf=r'(?:p|linked)\d+_\d+_\d+'
        parent=r'(?:p|linked)\d+_\d+'
    elif re.fullmatch('Edge(Shared|Center|Single|HybridP|LayerR)[0-9_]+',name):
        leaf=r'x[\d_]+'
        parent=r'y[\d_]+'
    elif name in ('EdgePrivate321','EdgePalTest'):
        leaf=r't[\d_]+'
        parent=r'(?:pair|block)[\d_]+'
    else:
        return body
    body,n=re.subn(r'^theorem '+leaf+r' : [^\n]+\n','',body,flags=re.M)
    def change(m):
        proof='decide +kernel'
        for family in ['Single','Center','Shared']:
            if name.startswith('Edge'+family):
                s=family.lower()
                proof=('\n  have pass : '+m[2].replace('(test ',f'(NatCube.{s}Test ')+' := by decide +kernel\n'
                       '  exact List.all_eq_true.mpr fun a ha => NatCube.'+s+'_sound ha (List.all_eq_true.mp pass a ha)')
        return m[1]+proof+'\n'
    body,k=re.subn(r'^(theorem '+parent+r' : (.+ = true) := by)\n(?:  [^\n]*\n)+',change,body,flags=re.M)
    if not k and not n:return body
    assert k and n>=k,(name,n,k)
    return body.replace('bydecide','by decide')

def assemble():
    z=ZipFile('PC657-kernel.zip')
    def read(path):
        return z.read('PC657-kernel/'+path).decode()
    modules=read('modules.txt').splitlines()
    modules=modules[:modules.index('EdgeFinal')+1]
    imports=[]
    sections=[]
    for name in modules:
        src=read(name+'.lean')
        head,body=src.split('@[expose] public section',1)
        for line in head.splitlines():
            if line.startswith('public import Mathlib') and line not in imports:
                imports.append(line)
        body=merge(name,body)
        if name=='Repair':body+='\nend PC000657.Strip\n'
        body=re.sub(r'^#print axioms .*\n?', '',body,flags=re.M)
        body=re.sub(r'^set_option maxHeartbeats [0-9]+$', 'set_option maxHeartbeats 600000000',body,flags=re.M)
        sections.append('-- '+name+'\nsection\n'+body.strip()+'\nend\n')
    return '\n'.join(['module',*imports,'@[expose] public section',
        '-- Grigory I. Rubtsov. PC-657. GigaChat 4 708B (cloud.ru) and OpenAI Codex GPT-6.',
        *sections])
if __name__=='__main__':
    out=Path('official-submission/Solution.lean')
    out.parent.mkdir(exist_ok=True)
    s=assemble()
    print(len(s.encode()),'bytes')
    assert len(s.encode())<=2_000_000
    assert s.count('theorem fiveColorStrongSpatialMixing :')==1
    out.write_text(s)
