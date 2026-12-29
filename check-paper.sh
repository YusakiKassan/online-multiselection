#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if (( $# > 1 )) || [[ $# == 1 && $1 != --exact ]]; then
    echo 'Usage: bash check-paper.sh [--exact]' >&2
    exit 2
fi

name=online-multiselection
sha256sum --check --strict SHA256SUMS
unzip -p "$name-source.zip" "$name.tex" | cmp - "$name.tex"
unzip -tq companion/forest-multiselection-lean.zip

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp -- "$name.tex" "$build/"
(
    cd -- "$build"
    export SOURCE_DATE_EPOCH=946684800 FORCE_SOURCE_DATE=1 TZ=UTC
    for pass in 1 2 3; do
        pdflatex -no-shell-escape -halt-on-error -file-line-error \
            -interaction=nonstopmode "$name.tex" > "pass$pass.log" || {
            tail -n 35 "pass$pass.log" >&2
            exit 1
        }
    done
    if grep -E 'undefined references|Citation .* undefined|Rerun to get' pass3.log; then
        exit 1
    fi
    echo 'Rebuilt PDF'
    sha256sum "$name.pdf"
)
if [[ ${1-} == --exact ]]; then
    cmp "$name.pdf" "$build/$name.pdf"
    echo 'The rebuilt PDF matches the supplied PDF byte for byte.'
fi
