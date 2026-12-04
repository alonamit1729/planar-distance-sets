# planar-distance-sets: rules for every Claude session

This repo holds the papers on planar few-distance sets (g(7) = 16, g(8) = 19, and later ones) together with
everything needed to check them: LaTeX source, compiled PDF, programs, data, certificates, logs. It is the
**only** home for that material. The website repo `alonamit1729/affinemess-applets` only *shows* it (the
walkthrough page `16-7-proof.html`, the Fixed Distances table), and `alonamit1729/live-notebooks` only
*runs* it in the browser.

## Layout

- One folder per paper, named after the paper's `.tex` file: `seven-distances/`, `eight-distances/`.
  A new paper gets a new folder `<name>/` with `paper/<name>.tex` and `.pdf`, its programs and data, and a
  `README.md` that maps each result of the paper to the file that proves it and says how to run it.
- A side note that belongs to one paper lives inside that paper's folder (as `seven-distances/fourteen/`).
- Code shared between papers stays where it was first written (`seven-distances/fewdist.py`), imported by
  relative path (`../seven-distances`). Move it into a shared folder only when a third paper needs it, and
  then update every importer in the same commit.
- Add a row for every new folder to the table in the top-level `README.md`.

## Changing things

- Never change a computation silently. If a program changes, rerun what depends on it and update its logs
  and outputs in the same commit; say in the commit message what was rerun.
- A paper's PDF is rebuilt from its `.tex` in the same commit as any change to the `.tex`
  (`latexmk -pdf <name>.tex` in `paper/`, run twice if references changed); don't commit LaTeX aux files.
- Don't commit generated files over 1 MB unless they are needed to check the paper; gzip large JSONL, as in
  `eight-distances/c13/`. Files too large for git go on a GitHub release **of this repository** (never of
  `affinemess-applets` or any other repo), tagged `<paper>-<what>-v<n>` (as `g7-certificates-v1`), with a
  `SHA256SUMS` file among the assets and committed in the folder, and with the download links in the folder's
  README. Releases are made by Alon on github.com (sessions here cannot create them); after he publishes one,
  download the assets and check them against `SHA256SUMS` before pointing anything at it.
- Never rewrite history or force-push: papers and other repos cite commits and tags here.
- Commit only the paths you meant to change (`git add <paths>`, never `git add -A`); fetch and rebase
  onto `origin/main` right before pushing, since several sessions may work here.

## Links and versions

- Papers cite this repository as `https://github.com/alonamit1729/planar-distance-sets/tree/main/<folder>`;
  when a version is submitted or posted (Hexagon, arXiv, a journal), tag it (`g7-v1`, `g8-v1`, …), and cite
  the tag in that version.
- Before posting a version, check that every URL in its `.tex` resolves.
- When a folder or file that other places link to moves or is renamed, update in the same piece of work:
  the papers here, `tools/16-7-proof/build_page.py` (page and download) and `tools/fixed-distances`
  (citations, `reverify_published.py`) in `affinemess-applets`, and `build.py` in `live-notebooks`.
  Those builders expect a checkout of this repo next to theirs (`../planar-distance-sets`).
