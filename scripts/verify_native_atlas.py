"""Elaborate the Lean-native modular certificates with compiled mask operations.

Every certificate uses an ordinary soundness theorem and native_decide. The
three five-runner Atlas29 comparison cases use ordinary Lean kernel reduction.
"""
import argparse
import concurrent.futures
from pathlib import Path

from lean_build_env import PRIMES, ROOT, elaborate, prepare


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('primes', nargs='*', type=int, default=PRIMES)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--start-block', type=int, default=0)
    parser.add_argument('--end-block', type=int, default=100000)
    parser.add_argument('--minor', action='store_true', help='Check one to four active runners.')
    parser.add_argument('--resume', action='store_true', help='Reuse completed blocks from this exact run.')
    args = parser.parse_args()
    command, env = prepare(['+Shifted.ActiveChecks'], ['GridMachine', 'Scalar'])
    directory = 'MinorAtlas' if args.minor else 'NativeAtlas'
    sources = []
    for prime in args.primes:
        available = sorted((ROOT / 'Shifted' / directory).glob(f'P{prime}B*.lean'))
        for source in available:
            index = int(source.stem.split('B')[-1])
            if args.start_block <= index <= args.end_block:
                sources.append(source)
    if not sources:
        raise RuntimeError('No matching certificate blocks were found.')

    def check(source):
        duration = elaborate(Path(directory) / source.stem, command, env, args.resume, True)
        return source.stem, duration

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, duration in pool.map(check, sources):
            print(name, duration, flush=True)
    print('Checked', len(sources), 'modules.', flush=True)


if __name__ == '__main__':
    main()
