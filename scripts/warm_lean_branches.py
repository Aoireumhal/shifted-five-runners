"""Build wide local proof families in small groups before the main Lake build.

This only schedules ordinary Lake builds. The final Lake build checks the
dependency traces and determines whether any target is out of date.
"""
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / '.lake' / 'build' / 'lib' / 'lean'
IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Shifted(?:\.\w+)*)\s*$', re.M)
LAKE = 'lake'


def module_path(base, name, suffix):
    return (base / Path(*name.split('.'))).with_suffix(suffix)


def main():
    seen = set()
    families = []
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        source = module_path(ROOT, name, '.lean')
        children = list(dict.fromkeys(IMPORT.findall(source.read_text())))
        for child in children:
            visit(child)
        if len(children) >= 8:
            families.append(children)
    for target in sys.argv[1:]:
        visit(target)
    for children in families:
        missing = [name for name in children if not module_path(OUTPUT, name, '.trace').is_file()]
        for i in range(0, len(missing), 2):
            group = missing[i:i+2]
            print('Building', ', '.join(group), flush=True)
            subprocess.run([LAKE, 'build', *('+'+name for name in group)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
