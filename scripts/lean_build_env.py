"""Locate the pinned Lean tools and the native libraries used for proof replay."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / '.lake' / 'build' / 'lib' / 'lean'
OUTPUT = LIBRARY / 'Shifted'
PRIMES = [47, 53, 59, 61, 67, 71, 73, 79, 83, 89]


def prepare(required, engines):
    lake = 'lake'
    targets = [*required, *(f'+Shifted.{engine}:dynlib' for engine in engines)]
    subprocess.run([lake, 'build', *targets], cwd=ROOT, check=True)
    env = os.environ.copy()
    for name in ['LEAN_PATH', 'PATH']:
        env[name] = subprocess.check_output([lake, 'env', 'printenv', name], cwd=ROOT, text=True).strip()
    env['LEAN_NUM_THREADS'] = '1'
    lean = shutil.which('lean', path=env['PATH'])
    if lean is None:
        raise RuntimeError('The pinned Lake toolchain did not provide a Lean executable.')
    suffix = {'darwin': 'dylib', 'win32': 'dll'}.get(sys.platform, 'so')
    command = [lean]
    for engine in engines:
        libraries = list(LIBRARY.glob(f'*shifted_Shifted_{engine}.{suffix}'))
        if len(libraries) != 1:
            raise RuntimeError(f'Expected one compiled library for {engine}, found {libraries}')
        command.append('--load-dynlib=' + str(libraries[0]))
    return command, env


def elaborate(name, command, env, resume=False, warnings_as_errors=False):
    source = (ROOT / 'Shifted' / name).with_suffix('.lean')
    output = (OUTPUT / name).with_suffix('.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    if resume and output.is_file() and output.stat().st_mtime >= source.stat().st_mtime:
        return 'reused'
    start = time.monotonic()
    checked_args = ['-DwarningAsError=true'] if warnings_as_errors else []
    result = subprocess.run(
        [*command, *checked_args, '-o', str(output), str(source)], cwd=ROOT,
        env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if result.returncode != 0:
        raise RuntimeError(f'{source.name} failed to elaborate.\n{result.stdout}')
    return f'{time.monotonic() - start:.2f}s'


def require_outputs(paths, allow_wait):
    for path in paths:
        while not path.is_file():
            if not allow_wait:
                raise RuntimeError(f'Missing verified dependency {path}.')
            time.sleep(5)
