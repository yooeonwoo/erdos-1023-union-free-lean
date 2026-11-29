"""Compare the two definitions and three theorem headers with the pinned upstream bytes."""
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
upstream = Path(sys.argv[1]) if len(sys.argv) > 1 else root.parent / "formal-conjectures"
revision = "f606af160664c5a10952e9a957b100a1cd45bbeb"
family_file = "FormalConjecturesForMathlib/Combinatorics/SetFamily/UnionFree.lean"
problem_file = "FormalConjectures/ErdosProblems/1023.lean"


def source(path):
    return subprocess.check_output(["git", "-C", upstream, "show", f"{revision}:{path}"])


def declaration(data, name, theorem):
    opener = b"theorem " if theorem else b"(?:noncomputable )?def "
    ending = rb".*? := by(?=\n)" if theorem else rb".*?(?=\n\n)"
    matches = re.findall(b"^" + opener + re.escape(name.encode()) + rb"(?=[ :])" + ending,
                         data, flags=re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise ValueError(f"expected one declaration of {name}, found {len(matches)}")
    return matches[0]


print(f"FormalConjectures {revision}")
for name, filename, theorem in [
    ("SubfamilyUnionFree", family_file, False),
    ("F", problem_file, False),
    ("erdos_1023", problem_file, True),
    ("erdos_1023.variants.erdos_kleitman", problem_file, True),
    ("erdos_1023.variants.hunter", problem_file, True),
]:
    expected = declaration(source(filename), name, theorem)
    for target in ["Challenge.lean", "Solution.lean" if theorem else "Erdos1023UnionFree/Definitions.lean"]:
        actual = declaration((root / target).read_bytes(), name, theorem)
        if actual != expected:
            raise SystemExit(f"MISMATCH {target} {name}")
        print(f"identical {target} {name} ({len(expected)} bytes)")
