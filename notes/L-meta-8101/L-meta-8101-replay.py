#!/usr/bin/env python3
"""Check source provenance, build renamed Lean modules, or replay their compiled objects."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

NOTES = Path(__file__).resolve().parent
REVIEW = NOTES.parents[1]
PREFIX = 'PEqualNP.Research.L_meta_8101.L_meta_8101_'
PARENT_SHA = '711f8c0069648b52b464c7148be0cb5703068869d23477809e94ca7fa3d1cf20'
DEFAULT_ROOTS = ['ExactP27TenBeyondSixteen', 'P28VerifiedSquare', 'P8FullEnergy', 'P18SeparatedCost']
IMPORT_LINE = re.compile(rb'^import ([^\r\n]+)', re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(checkout, *args):
    return subprocess.check_output(['git', '-C', str(checkout), *args], text=True).strip()


def verify(index):
    for name, entry in index.items():
        source = (REVIEW / entry['path']).read_bytes()
        imports = [n.decode() for line in IMPORT_LINE.findall(source) for n in line.split()]
        if imports != entry['imports'] or digest(source) != entry['sha256']:
            raise ValueError(f'Import or source mismatch in {name}')
        def original_line(match):
            names = [n.decode() for n in match[1].split()]
            return b'import ' + b' '.join(index[n]['archived_module'].encode() if n in index else n.encode() for n in names)
        if digest(IMPORT_LINE.sub(original_line, source)) != entry['archived_sha256']:
            raise ValueError(f'Archived source mismatch in {name}')
    if digest((NOTES/'L-meta-8101-parent-statement.txt').read_bytes()) != PARENT_SHA:
        raise ValueError('Parent statement hash mismatch')


def in_dependency_order(index, roots):
    ordered = []
    finished = set()
    active = set()
    def visit(name):
        if name in finished:
            return
        if name in active:
            raise ValueError(f'Import cycle at {name}')
        active.add(name)
        for dep in index[name]['imports']:
            if dep != 'PEqualNP.Defs':
                visit(dep)
        active.remove(name)
        finished.add(name)
        ordered.append(name)
    for name in roots:
        visit(name)
    return ordered


def lake_environment(checkout, data, objects):
    lean_root = checkout/'lean'
    pinned = data['pinned_commit']
    protected = ['lean/lean-toolchain', 'lean/lake-manifest.json', 'lean/lakefile.toml',
                 'lean/PEqualNP/Defs.lean', 'lean/PEqualNP/Defs']
    # Compare the dependency trees and the working checkout. A review branch may add other files.
    for path, expected in data['dependency_git_objects'].items():
        if git(checkout, 'rev-parse', 'HEAD:'+path) != expected:
            raise ValueError(f'{path} differs from the project inputs at {pinned}')
    if git(checkout, 'status', '--porcelain=v1', '--', *protected):
        raise ValueError('The pinned project dependency files have local modifications')
    if (lean_root/'lean-toolchain').read_text().strip() != data['toolchain']:
        raise ValueError('Unexpected toolchain')
    query = "import os,json; print(json.dumps({k:os.environ.get(k,'') for k in ['LEAN_PATH','PATH','LD_LIBRARY_PATH']}))"
    lake = json.loads(subprocess.check_output(['lake', 'env', 'python3', '-c', query], cwd=lean_root, text=True))
    env = os.environ.copy()
    for key, value in lake.items():
        if value:
            env[key] = os.pathsep.join(str((lean_root/part).resolve()) for part in value.split(os.pathsep) if part)
    env['LEAN_PATH'] = str(objects) + os.pathsep + env['LEAN_PATH']
    lean = shutil.which('lean', path=env['PATH'])
    checker = shutil.which('leanchecker', path=env['PATH'])
    if not lean or not checker or 'version 4.36.0' not in subprocess.check_output([lean,'--version'],env=env,text=True):
        raise ValueError('The pinned Lean 4.36.0 compiler and leanchecker are required')
    return lean, checker, env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['verify','build','replay'])
    parser.add_argument('--checkout', type=Path, help='Existing offline project checkout with the pinned built definitions and Mathlib')
    parser.add_argument('--objects', type=Path, help='Empty private directory for build, or compiled review objects for replay')
    select = parser.add_mutually_exclusive_group()
    select.add_argument('--all', action='store_true')
    select.add_argument('--module', action='append', help='A review module (archived short name or current qualified name). May be repeated.')
    args = parser.parse_args()
    data = json.loads((NOTES/'L-meta-8101-module-index.json').read_text())
    index = data['modules']
    verify(index)
    roots = sorted(index) if args.all else [n if n.startswith(PREFIX) else PREFIX+n for n in (args.module or DEFAULT_ROOTS)]
    order = in_dependency_order(index, roots)
    print(f'Verified {len(index)} current and historical source hashes and the parent; selected closure has {len(order)} modules.', flush=True)
    if args.mode=='verify':
        return
    if args.checkout is None or args.objects is None:
        parser.error('build and replay require --checkout and --objects')
    objects = args.objects.resolve()
    lean, checker, env = lake_environment(args.checkout.resolve(),data,objects)
    if args.mode=='build':
        objects.mkdir(parents=True,exist_ok=True)
        if any(objects.iterdir()):
            parser.error('Select an empty private output directory for a clean build')
        # Lean resolves a top-level package to one search root. Expose only its
        # pinned Defs artifacts alongside the newly built PEqualNP.Research modules.
        installed = args.checkout.resolve()/'lean/.lake/build/lib/lean/PEqualNP'
        if not (installed/'Defs.olean').is_file() or not (installed/'Defs').is_dir():
            raise ValueError('Build the pinned PEqualNP.Defs before running this review')
        package = objects/'PEqualNP'
        package.mkdir()
        for dep in [installed/'Defs', *sorted(installed.glob('Defs.*'))]:
            (package/dep.name).symlink_to(dep, target_is_directory=dep.is_dir())
        for i,n in enumerate(order,1):
            out = objects/Path(*n.split('.')).with_suffix('.olean')
            out.parent.mkdir(parents=True,exist_ok=True)
            print(f'{i}/{len(order)} {n}',flush=True)
            subprocess.run([lean,'-j1','--root='+str(REVIEW/'lean'),'-o',str(out),str(REVIEW/index[n]['path'])],cwd=REVIEW/'lean',env=env,check=True)
    else:
        for n in roots:
            if not (objects/Path(*n.split('.')).with_suffix('.olean')).is_file():
                raise ValueError('No review object for '+n)
            subprocess.run([checker,'-v',n],cwd=REVIEW/'lean',env=env,check=True)


if __name__=='__main__':
    main()
