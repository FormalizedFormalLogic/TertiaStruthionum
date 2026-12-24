default:
    @just --list

cache:
    lake exe cache get
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/Foundation --package Foundation \
      || echo "Foundation's cache is incomplete; the build will compile the rest from source"
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/AlphaCentauri --package AlphaCentauri \
      || echo "AlphaCentauri's cache is incomplete; the build will compile the rest from source"
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/TertiaStruthionum \
      || echo "TertiaStruthionum's cache is incomplete; the build will compile the rest from source"

build: cache
    lake build

axiom-audit:
    lake exe forgive TertiaStruthionum

# The library states no open problem yet; drop `--allow-empty` with the first one.
open-problems:
    lake exe open_problems TertiaStruthionum --repository FormalizedFormalLogic/TertiaStruthionum \
      --output pages/open-problems/open-problems.json --allow-empty

import-graph:
    lake exe graph --to TertiaStruthionum import_graph.png import_graph.pdf import_graph.html

mk-all:
    lake exe mk_all --lib TertiaStruthionum --module
