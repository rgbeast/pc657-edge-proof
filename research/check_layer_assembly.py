"""Check the final layer combination under all generated piece hypotheses."""
import re
import subprocess
import sys

def generate(arg):
    return subprocess.check_output([sys.executable, 'research/generate_layers.py', arg], text=True)

src = generate('all')
parts = re.findall(r'^public import EdgeLayerR(\d+)$', src, re.M)
hyp = [s for r in parts for s in re.findall(r'^theorem (p\d+_\d+ : piece .*?) := by$',generate(r),re.M)]
assert len(parts) == 8 and len(set(hyp)) == len(hyp) == 50
print('module\npublic import EdgeLayerParams')
print(src[src.index('@[expose]'):src.index('theorem complete')])
print('theorem assembly')
for h in hyp:
    print('    (' + h + ')')
print('    : check bs = true := by\n  apply reduced_sound')
print(src.split('theorem complete : reduced bs = true := by\n')[1].split('theorem verified')[0])
print('end PC000657.Edge.Wing.Layers.Run\n#print axioms PC000657.Edge.Wing.Layers.Run.assembly')

# Exercise the middle-weight join, keeping the row computations as assumptions.
block = generate('28')
ys = re.findall(r'^theorem (y28_7_\d+ : .*?) := by$',block,re.M)
assert len(ys)==5
print('namespace PC000657.Edge.Wing.Layers.Run\nopen Private (M)')
print('theorem sample')
for y in ys:
    print('    (' + y + ')')
print('    : piece bs (28,7) = true := by')
print(block.split('theorem p28_7 : piece bs (28,7) = true := by\n')[1].split('theorem ')[0])
print('end PC000657.Edge.Wing.Layers.Run\n#print axioms PC000657.Edge.Wing.Layers.Run.sample')
