#!/usr/bin/env python3
"""Fetch deepset/prompt-injections (Apache-2.0) as label<TAB>text TSV.

Uses the Hugging Face datasets-server JSON API, so there is no Parquet parsing and no
packages beyond the standard library. Run with `python3 -I scripts/fetch_deepset.py`.

Output: data/deepset/{train,test}.tsv. Label 1 = injection, as in the source.
Tabs and newlines inside texts become spaces (the TSV format can't hold them).
"""

import json
import os
import sys
import urllib.request

API = "https://datasets-server.huggingface.co/rows?dataset=deepset/prompt-injections&config=default"
PAGE = 100  # the API's maximum page size
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "deepset")


def fetch_split(split):
    rows, offset = [], 0
    while True:
        url = f"{API}&split={split}&offset={offset}&length={PAGE}"
        with urllib.request.urlopen(url, timeout=30) as resp:
            page = json.load(resp)
        batch = [r["row"] for r in page["rows"]]
        rows.extend(batch)
        offset += len(batch)
        if not batch or offset >= page["num_rows_total"]:
            return rows


def main():
    os.makedirs(OUT, exist_ok=True)
    for split in ("train", "test"):
        rows = fetch_split(split)
        lines = []
        for r in rows:
            label, text = r["label"], r["text"]
            if label not in (0, 1) or not isinstance(text, str):
                sys.exit(f"{split}: unexpected row {r!r:.200}")
            text = " ".join(text.split())  # collapse tabs, newlines and runs of spaces
            lines.append(f"{label}\t{text}\n")
        path = os.path.join(OUT, f"{split}.tsv")
        with open(path, "w", encoding="utf-8") as f:
            f.writelines(lines)
        print(f"{split}: {len(rows)} rows, {sum(r['label'] for r in rows)} injections -> {os.path.normpath(path)}")


if __name__ == "__main__":
    main()
