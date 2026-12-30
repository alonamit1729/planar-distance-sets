"""List the Lean modules of a Lake project and every import that no file provides.

Usage: python3 -I imports.py <project root> [<library> ...]
Default libraries: Reusable Application. Prints a summary; with --list prints the modules.
"""
import os, re, sys

def modules(root, libs):
    mods = {}
    for lib in libs:
        for d, _, fs in os.walk(os.path.join(root, lib)):
            for f in fs:
                if f.endswith('.lean'):
                    p = os.path.join(d, f)
                    mods[os.path.relpath(p, root)[:-5].replace(os.sep, '.')] = p
    return mods

IMPORT = re.compile(r'^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)')

def imports(path):
    out = []
    with open(path, encoding='utf-8') as f:
        for i, line in enumerate(f, 1):
            m = IMPORT.match(line)
            if m:
                out.append((i, m.group(1)))
    return out

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    root = args[0]
    libs = args[1:] or ['Reusable', 'Application']
    mods = modules(root, libs)
    missing = {}
    deps = {}
    for m, p in sorted(mods.items()):
        deps[m] = []
        for line, imp in imports(p):
            if imp.split('.')[0] in libs:
                deps[m].append(imp)
                if imp not in mods:
                    missing.setdefault(imp, []).append((m, line))
    # modules that depend, directly or not, on a missing module
    blocked = set()
    changed = True
    while changed:
        changed = False
        for m in mods:
            if m not in blocked and any(d in blocked or d in missing for d in deps[m]):
                blocked.add(m); changed = True
    if '--list' in sys.argv:
        for m in sorted(mods): print(m)
        return
    if '--blocked' in sys.argv:
        for m in sorted(blocked): print(m)
        return
    for lib in libs:
        print(f'{lib}: {sum(1 for m in mods if m.split(".")[0] == lib)} modules')
    print(f'total: {len(mods)} modules')
    print(f'imports that no file provides: {len(missing)}')
    for imp, users in sorted(missing.items()):
        for m, line in users:
            print(f'  {imp}  (imported by {m}, line {line})')
    print(f'modules that depend on a missing import: {len(blocked)}')
    print(f'modules that do not: {len(mods) - len(blocked)}')

main()
