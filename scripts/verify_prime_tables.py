"""Check the conservative prefix masks and the expansion of every positive grid orbit."""
import argparse
from pathlib import Path

from lean_build_env import OUTPUT, PRIMES, ROOT, elaborate, prepare, require_outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('primes', nargs='*', type=int, default=PRIMES)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--wait-for-blocks', action='store_true')
    args = parser.parse_args()
    command, env = prepare(['+Shifted.Cyclic'], ['ScanMachine'])

    def check(namespace, prime):
        name = Path(namespace) / f'P{prime}'
        duration = elaborate(name, command, env, args.resume)
        print(name, duration, flush=True)

    for prime in args.primes:
        check('Tables', prime)
        check('Prefixes', prime)
        for namespace in ['NativeAtlas', 'MinorAtlas']:
            sources = (ROOT / 'Shifted' / namespace).glob(f'P{prime}B*.lean')
            require_outputs((OUTPUT / namespace / (src.stem + '.olean') for src in sources), args.wait_for_blocks)
        check('PrimeAtlas', prime)
        check('PrimeCheck', prime)
    print('Certified complete coverage tables for', args.primes, flush=True)


if __name__ == '__main__':
    main()
