#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
#
# Downloads and builds CaDiCaL 3.1.0 into third_party/cadical/.
# Run from the repository root: bash scripts/setup_cadical.sh

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
INSTALL_DIR="$REPO_ROOT/third_party/cadical"
CADICAL_VERSION="3.1.0"
CADICAL_URL="https://github.com/arminbiere/cadical/archive/refs/tags/rel-${CADICAL_VERSION}.tar.gz"

echo "[setup_cadical] Installing CaDiCaL ${CADICAL_VERSION} -> ${INSTALL_DIR}"

if [ -f "${INSTALL_DIR}/build/libcadical.a" ]; then
    echo "[setup_cadical] libcadical.a already present, skipping."
    exit 0
fi

mkdir -p "${INSTALL_DIR}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[setup_cadical] Downloading..."
curl -L --silent --show-error "${CADICAL_URL}" -o "${TMP_DIR}/cadical.tar.gz"

echo "[setup_cadical] Extracting..."
tar -xzf "${TMP_DIR}/cadical.tar.gz" -C "${TMP_DIR}"
SRC_DIR="${TMP_DIR}/cadical-rel-${CADICAL_VERSION}"

echo "[setup_cadical] Configuring and building..."
cd "${SRC_DIR}"
./configure
make -j"$(nproc)"

rm -rf "${INSTALL_DIR}/src"
cp -r src "${INSTALL_DIR}/src"
mkdir -p "${INSTALL_DIR}/build"
cp build/libcadical.a "${INSTALL_DIR}/build/"

echo "[setup_cadical] Done. ${INSTALL_DIR}/build/libcadical.a is ready."
