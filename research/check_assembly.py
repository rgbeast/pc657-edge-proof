"""Test the five generated final combinations with individual pieces as hypotheses."""
import os
import re
import subprocess
import sys

print("module\npublic import EdgeKernelTarget\npublic import EdgeWingLive\n@[expose] public section")
for family in ["shared", "single", "center", "wing 2", "wing 3"]:
    name, *extra = family.split()
    def generate(arg):
        return subprocess.check_output(
            [sys.executable, f"research/generate_{name}.py", *extra, arg],
            env={**os.environ, "PYTHONPATH": "."}, text=True)
    source = generate("all")
    ids = re.findall(r"^public import Edge\w*?(\d+)$", source, re.M)
    assert len(ids) == (15 if extra else 5 if name == "single" else 10)
    header = source[source.index("namespace "):source.index("theorem complete")]
    print(header)
    goal, proof = source.split("theorem verified : ")[1].splitlines()[0].split(" := ")
    print("theorem combine_pieces")
    for i in ids:
        prop = generate(i).split(f"theorem slab{i} : ")[1].split(" := by")[0]
        assert prop.endswith(" = true")
        print(f"    (slab{i} : {prop})")
    print(f"    : {goal} := by")
    if proof != "complete":
        assert proof == "Wing.live_sound complete"
        print("  apply Wing.live_sound")
    print(source.split(" = true := by\n", 1)[1].split("theorem verified")[0])
    print("end", header.split()[1])
    print("#print axioms", header.split()[1]+".combine_pieces")
