# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)

CXX      := g++
CXXFLAGS := -O3 -std=c++17 -Wall -Wextra
LDFLAGS  := -lOpenCL

.PHONY: all clean

all: sfs_trail sfs_hybrid

sfs_hybrid: host/sfs_hybrid.cpp host/sbit_core.hpp third_party/cadical/build/libcadical.a
	$(CXX) $(CXXFLAGS) -pthread -Ithird_party/cadical/src \
		host/sfs_hybrid.cpp third_party/cadical/build/libcadical.a \
		-o sfs_hybrid $(LDFLAGS)

sfs_trail: host/sfs_trail.cpp host/sbit_core.hpp host/shadow_naf_prop.hpp third_party/cadical/build/libcadical.a
	$(CXX) $(CXXFLAGS) -pthread -Ithird_party/cadical/src \
		host/sfs_trail.cpp third_party/cadical/build/libcadical.a \
		-o sfs_trail

clean:
	rm -f sfs_trail sfs_hybrid
