"""Compile the entire finite scan and the unlimited five-speed theorem."""
import argparse

from lean_build_env import OUTPUT, PRIMES, elaborate, prepare, require_outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wait', action='store_true')
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--numeric-only', action='store_true')
    args = parser.parse_args()
    targets = ['+Shifted.FiniteConnection', '+Shifted.CertifiedHeight']
    if not args.numeric_only:
        # Complete is elaborated directly and also imports Dilation.
        targets.append('+Shifted.Dilation')
    command, env = prepare(targets, ['ScanMachine', 'FrameMachine'])

    def check(name):
        print('Elaborating', name, flush=True)
        duration = elaborate(name, command, env, args.resume)
        print('Verified', name, duration, flush=True)

    require_outputs((OUTPUT / 'Prefixes' / f'P{p}.olean' for p in PRIMES), args.wait)
    check('InstanceData')
    check('CensusVerified')
    if not args.numeric_only:
        require_outputs((OUTPUT / 'PrimeCheck' / f'P{p}.olean' for p in PRIMES), args.wait)
        check('CompleteCensus')
        check('Complete')


if __name__ == '__main__':
    main()
