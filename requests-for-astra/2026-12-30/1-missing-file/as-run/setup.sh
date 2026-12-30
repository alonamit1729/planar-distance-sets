#!/bin/bash
# Independent replay of the Lean project for Price's Assertion A (PriceEntropy24), as archived by ChatGPT.
set -x
cd /home/user/lean-replay
date -u
if [ ! -x lean-4.36.0-linux/bin/lake ]; then
  curl -sS -L --retry 4 -o lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst || exit 11
  pip install --quiet zstandard || exit 12
  python3 -I - <<'PY' || exit 13
import zstandard, tarfile
with open('/home/user/lean-replay/lean.tar.zst','rb') as f:
    d = zstandard.ZstdDecompressor()
    with d.stream_reader(f) as r:
        with tarfile.open(fileobj=r, mode='r|') as t:
            t.extractall('/home/user/lean-replay')
PY
  rm -f lean.tar.zst
fi
export PATH=/home/user/lean-replay/lean-4.36.0-linux/bin:$PATH
lean --version || exit 14
rm -rf proj && mkdir proj && cp -r /home/user/pc-archive/plane-configurations/05-formalization/PriceEntropy24 proj/ || exit 15
cd proj/PriceEntropy24
date -u
lake update 2>&1 | tail -20
cat lake-manifest.json | head -60
date -u
lake exe cache get 2>&1 | tail -8
date -u
echo SETUP-DONE
