#!/usr/bin/env python3
"""Write SHA256SUMS for every file of this folder (run after an intentional edit, then verify.py)."""
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SKIP_DIRS = {'__pycache__', 'build', 'release', 'work', '.git'}
SKIP_FILES = {'SHA256SUMS', 'verification.json', 'verification.local.json'}


def main():
    records = []
    for path in sorted(ROOT.rglob('*')):
        rel = path.relative_to(ROOT)
        if not path.is_file() or SKIP_DIRS & set(rel.parts) or rel.as_posix() in SKIP_FILES:
            continue
        h = hashlib.sha256()
        with path.open('rb') as f:
            for part in iter(lambda: f.read(1024 * 1024), b''):
                h.update(part)
        records.append(h.hexdigest() + '  ' + rel.as_posix())
    (ROOT / 'SHA256SUMS').write_text('\n'.join(records) + '\n', encoding='utf-8', newline='\n')
    print(f'Wrote SHA256SUMS for {len(records)} files. Run verify.py next.')


if __name__ == '__main__':
    main()
