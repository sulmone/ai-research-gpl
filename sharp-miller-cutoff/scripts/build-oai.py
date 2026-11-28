"""Build only the import closure of OpenAI's Dirichlet seven-eighths theorem."""

import argparse
import os
import re
import subprocess
from graphlib import TopologicalSorter
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("oai", type=Path)
parser.add_argument("pnt", type=Path)
parser.add_argument("rellich", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--list", action="store_true", help="print the source build order and exit")
args = parser.parse_args()
oai, pnt, rellich, output = args.oai, args.pnt, args.rellich, args.output
roots = {"OAI": oai / "lean", "PrimeNumberTheoremAnd": pnt, "RellichKondrachov": rellich}
target = "OAI.NumberTheory.DirichletL.Nonvanishing"
imports = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)
graph = {}
pending = [target]


def source(module):
    return roots[module.split(".", 1)[0]] / (module.replace(".", "/") + ".lean")


while pending:
    module = pending.pop()
    if module in graph:
        continue
    children = [dep for dep in imports.findall(source(module).read_text())
                if dep.split(".", 1)[0] in roots]
    graph[module] = children
    pending.extend(children)

order = tuple(TopologicalSorter(graph).static_order())
if args.list:
    print(*order, sep="\n")
    raise SystemExit(0)

print(f"{len(graph)} modules in the pinned OpenAI import closure", flush=True)
# The caller sets LEAN_PATH to the matching Mathlib library and its dependencies.
env = dict(os.environ, LEAN_PATH=str(output) + os.pathsep + os.environ["LEAN_PATH"])
for module in order:
    dest = output / (module.replace(".", "/") + ".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lean", "-DautoImplicit=false", "--root=" + str(roots[module.split(".", 1)[0]]),
                    "-o", dest, source(module)], env=env, check=True)
    print("built", module, flush=True)
