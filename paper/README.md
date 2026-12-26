# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computations for odd metamour periods of circulant graphs. | Sections 1, 4, 7 | 1 s |
| `paper/figures/make_discovery_architecture.py` | Discovery and proof architecture for odd metamour periods of circulants. | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Page-1 hero figure: odd metamour periods of connected circulant graphs. | Section 7 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-18-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `75c754a72b0070d923e171f6dad897724b95dd9c702b2cfb433994d8ac88f74b`; of this copy: `dec632d009fe5ca70ebaa5b11e8a1080d98629e5f51b77b4c1882207bd3b30d8`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `d131b23d8a27a86ff114b2dc81d42f15e3f1e6d964ec16f29777f68759985efe`; of this copy: `7e0123d296db148ec425bab78b2e56a8a7e793480bba08e0b2b5330fecd9304d`.
