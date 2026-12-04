#!/usr/bin/env python3
"""Check stopped-region table bounds using genuine CPF 6 certificates."""
import argparse
import concurrent.futures
import copy
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import time
import xml.etree.ElementTree as ET


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checker', type=Path, required=True)
    parser.add_argument('--certificate', type=Path, action='append', required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (16_000_000_000, 16_000_000_000))
    args.out.mkdir(parents=True, exist_ok=False)
    cases = []
    for i, certificate in enumerate(args.certificate):
        root = ET.parse(certificate).getroot()
        assert root.find('proof/prologEstablishedStoppedSEGMixedProof') is not None
        def save(name, tree, code, verdict):
            path = args.out / f'{i}-{name}.xml'
            ET.ElementTree(tree).write(path, encoding='utf-8')
            cases.append((path, code, verdict))
        save('genuine', root, 0, 'CERTIFIED\n')
        for selector, fields in [('.//prologEvaluationControl', ['returnStates', 'contexts']),
                                 ('proof/*/components/existingComponent/prologTripleRegion', ['freeKnowledge'])]:
            for j, node in enumerate(root.findall(selector)):
                for field in fields:
                    assert len(node.find(field)) > 0
                    changed = copy.deepcopy(root)
                    changed.findall(selector)[j].find(field).clear()
                    save(f'{field}-{j}-empty', changed, 1, 'REJECTED\n')
    checker = args.checker.resolve()
    pin = hashlib.sha256(checker.read_bytes()).hexdigest()
    def run(task):
        (path, code, verdict), repeat = task
        start = time.monotonic()
        try:
            result = subprocess.run([str(checker), str(path)], capture_output=True, text=True, timeout=300)
            row = dict(exit=result.returncode, stdout=result.stdout, stderr=result.stderr,
                       passed=result.returncode == code and result.stdout == verdict)
        except subprocess.TimeoutExpired:
            row = dict(exit='timeout', passed=False)
        return dict(case=path.name, run=repeat, expected_exit=code, expected_stdout=verdict,
                    certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                    binary_sha256=pin, seconds=time.monotonic()-start, **row)
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        rows = list(pool.map(run, [(case, repeat) for case in cases for repeat in [1, 2]]))
    (args.out/'results.json').write_text(json.dumps(rows, indent=2)+'\n')
    print(json.dumps(dict(checks=len(rows), failures=sum(not r['passed'] for r in rows))))
    raise SystemExit(any(not r['passed'] for r in rows))


if __name__ == '__main__':
    main()
