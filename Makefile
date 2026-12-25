SHELL := /bin/sh
UNAME_S := $(shell uname -s)
FLOW_DIR ?= ../FLOW
FLOW_BIN ?= $(FLOW_DIR)/build/flow
AUDITOR_BIN ?= $(or $(shell command -v auditor 2>/dev/null),$(HOME)/.local/bin/auditor)
BUILD := build
LEAN ?= $(or $(shell command -v lean 2>/dev/null),$(HOME)/.elan/bin/lean)
AR ?= ar

ifeq ($(UNAME_S),Darwin)
LLVM_PREFIX ?= /opt/homebrew/opt/llvm/bin
LDFLAGS_STRIP := -Wl,-dead_strip
else
LLVM_PREFIX ?= /usr/bin
LDFLAGS_STRIP := -Wl,--gc-sections
endif
ifneq ($(wildcard $(LLVM_PREFIX)/clang),)
DEFAULT_CC := $(LLVM_PREFIX)/clang
DEFAULT_CXX := $(LLVM_PREFIX)/clang++
DEFAULT_FMT := $(LLVM_PREFIX)/clang-format
else
DEFAULT_CC := clang
DEFAULT_CXX := clang++
DEFAULT_FMT := clang-format
endif
ifeq ($(origin CC),default)
CC := $(DEFAULT_CC)
endif
ifeq ($(origin CXX),default)
CXX := $(DEFAULT_CXX)
endif
CLANG_FORMAT ?= $(DEFAULT_FMT)

C17_RING0_FLAGS := -std=c17 -O2 -ffreestanding -nostdlib -fno-builtin -fno-stack-protector \
	-fno-jump-tables -mgeneral-regs-only -ffunction-sections -fdata-sections \
	-Wall -Wextra -Werror -Wpedantic -Wconversion -Wundef -Wmissing-prototypes
C17_HOST_FLAGS := -std=c17 -O2 -ffunction-sections -fdata-sections \
	-Wall -Wextra -Werror -Wpedantic -Wconversion -Wundef -Wmissing-prototypes
INC_RING0 := -Iinclude -I$(BUILD) -isystem $(FLOW_DIR)/core -isystem $(FLOW_DIR)/sdk
INC_HOST := -Iinclude -I$(BUILD) -isystem $(FLOW_DIR)/core -isystem $(FLOW_DIR)/sdk
AUDITOR_INC := -Iinclude -I$(BUILD) -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk

RING0_C_SRCS := src/info_ring0.c src/info_superpos_ring0.c src/info_superpos_ml_ring0.c \
	src/info_cond_ring0.c src/info_orth_lifting_ring0.c
RING0_OBJS := $(BUILD)/info_ring0.o $(BUILD)/info_superpos_ring0.o \
	$(BUILD)/info_superpos_ml_ring0.o $(BUILD)/info_cond_ring0.o \
	$(BUILD)/info_orth_lifting_ring0.o

HOST_HEADERS := include/info_cond_ring0.h include/info_sheaf.h include/info_bundle.h
HOST_C_SOURCES := $(HOST_HEADERS) \
	src/info_cond_ring0.c \
	src/info_sheaf.c \
	src/info_bundle_internal.h src/info_bundle.c src/info_bundle_posix.c \
	tests/test_info_host.c
C_SOURCES := include/info.h include/info_superpos_ring0.h include/info_superpos_ml_ring0.h \
	include/info_orth_lifting_ring0.h \
	src/info_ring0.c src/info_superpos_ring0.c src/info_superpos_ml_ring0.c \
	src/info_orth_lifting_ring0.c \
	src/info_decomp_main.c src/info_cert.h src/info_cli.c \
	tests/test_info_oracle.c tests/test_orth_lifting_ring0.c $(HOST_C_SOURCES)

.PHONY: all clean fmt test verify-all verify \
	gate1-pod-abi gate2-ring0-audit gate3-selftest \
	gate4-cli-audit gate5-oracle gate7-format host-audit host-test orth-lifting-test

all: $(BUILD)/libinfo.a $(BUILD)/info $(BUILD)/info_decomp $(BUILD)/libinfo_host.a

$(BUILD)/info_wasm_abi.h: spec/info_wasm_abi.lean
	@mkdir -p $(BUILD)
	$(FLOW_BIN) pod check $<
	$(FLOW_BIN) pod emit c17 $< $@ --prefix INFO_WASM_ABI

$(BUILD)/info_ring0.o: src/info_ring0.c include/info.h
	@mkdir -p $(BUILD)
	$(CC) $(C17_RING0_FLAGS) $(INC_RING0) -c $< -o $@

$(BUILD)/info_superpos_ring0.o: src/info_superpos_ring0.c include/info_superpos_ring0.h include/info_unitary_ring0.h
	@mkdir -p $(BUILD)
	$(CC) $(C17_RING0_FLAGS) $(INC_RING0) -c $< -o $@

$(BUILD)/info_superpos_ml_ring0.o: src/info_superpos_ml_ring0.c include/info_superpos_ml_ring0.h include/info_unitary_ring0.h
	@mkdir -p $(BUILD)
	$(CC) $(C17_RING0_FLAGS) $(INC_RING0) -c $< -o $@

$(BUILD)/libinfo.a: $(BUILD)/info_ring0.o $(BUILD)/info_superpos_ring0.o $(BUILD)/info_superpos_ml_ring0.o
	$(AR) rcs $@ $^

$(BUILD)/info_cond_ring0.o: src/info_cond_ring0.c include/info_cond_ring0.h
	@mkdir -p $(BUILD)
	$(CC) $(C17_RING0_FLAGS) $(INC_RING0) -c $< -o $@

$(BUILD)/info_orth_lifting_ring0.o: src/info_orth_lifting_ring0.c include/info_orth_lifting_ring0.h
	@mkdir -p $(BUILD)
	$(CC) $(C17_RING0_FLAGS) $(INC_RING0) -c $< -o $@

$(BUILD)/test_orth_lifting_ring0: tests/test_orth_lifting_ring0.c $(BUILD)/info_orth_lifting_ring0.o $(BUILD)/libinfo.a include/info_orth_lifting_ring0.h include/info_unitary_ring0.h include/info.h include/info_superpos_ring0.h
	$(CC) $(C17_HOST_FLAGS) $(INC_HOST) $(LDFLAGS_STRIP) tests/test_orth_lifting_ring0.c $(BUILD)/info_orth_lifting_ring0.o $(BUILD)/libinfo.a -o $@

$(BUILD)/info_sheaf.o: src/info_sheaf.c include/info_sheaf.h include/info.h include/info_cond_ring0.h $(FLOW_DIR)/sdk/flow_prim.h
	@mkdir -p $(BUILD)
	$(CC) $(C17_HOST_FLAGS) $(INC_HOST) -c $< -o $@

$(BUILD)/info_bundle.o: src/info_bundle.c src/info_bundle_internal.h include/info_bundle.h include/info_sheaf.h include/info.h $(FLOW_DIR)/sdk/flow_prim.h
	@mkdir -p $(BUILD)
	$(CC) $(C17_HOST_FLAGS) $(INC_HOST) -c $< -o $@

$(BUILD)/info_bundle_posix.o: src/info_bundle_posix.c src/info_bundle_internal.h include/info_bundle.h include/info_sheaf.h include/info.h $(FLOW_DIR)/sdk/flow_prim.h
	@mkdir -p $(BUILD)
	$(CC) $(C17_HOST_FLAGS) $(INC_HOST) -c $< -o $@

HOST_OBJS := $(BUILD)/info_cond_ring0.o $(BUILD)/info_sheaf.o \
	$(BUILD)/info_bundle.o $(BUILD)/info_bundle_posix.o

$(BUILD)/libinfo_host.a: $(HOST_OBJS)
	$(AR) rcs $@ $^

$(BUILD)/test_info_host: tests/test_info_host.c $(BUILD)/libinfo_host.a $(BUILD)/libinfo.a
	$(CC) $(C17_HOST_FLAGS) $(INC_HOST) $(LDFLAGS_STRIP) $< $(BUILD)/libinfo_host.a $(BUILD)/libinfo.a -o $@

$(BUILD)/test_info_oracle: tests/test_info_oracle.c $(BUILD)/libinfo.a $(BUILD)/info_wasm_abi.h
	$(CC) $(C17_HOST_FLAGS) $(INC_HOST) $(LDFLAGS_STRIP) $< $(BUILD)/libinfo.a -o $@

$(BUILD)/info_decomp: $(BUILD)/info_ring0.o src/info_decomp_main.c include/info.h
	$(CC) $(C17_HOST_FLAGS) $(INC_HOST) $(LDFLAGS_STRIP) $(BUILD)/info_ring0.o src/info_decomp_main.c -o $@

$(BUILD)/info: $(BUILD)/info_ring0.o $(BUILD)/info_superpos_ring0.o $(BUILD)/info_superpos_ml_ring0.o src/info_cli.c src/info_cert.h include/info.h include/info_superpos_ring0.h include/info_superpos_ml_ring0.h $(BUILD)/info_wasm_abi.h
	$(CC) $(C17_HOST_FLAGS) $(INC_HOST) $(LDFLAGS_STRIP) $(BUILD)/info_ring0.o $(BUILD)/info_superpos_ring0.o $(BUILD)/info_superpos_ml_ring0.o src/info_cli.c -o $@

gate1-pod-abi: $(BUILD)/info_wasm_abi.h
	@echo "[Gate 1] Auditing Pure-Init Lean POD ABI spec (0 .olean)..."
	$(FLOW_BIN) pod check spec/info_wasm_abi.lean
	$(LEAN) -DwarningAsError=true spec/info_wasm_abi.lean
	@echo '#include "info_wasm_abi.h"' | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_HOST) -
	@echo "[Gate 1] PASS (spec/info_wasm_abi.lean Pure-Init + C++20 clean)"

gate2-ring0-audit: $(RING0_OBJS) $(BUILD)/libinfo.a
	@echo "[Gate 2] Auditing Ring-0 freestanding Pure-GPR objects..."
	@for obj in $(RING0_OBJS); do \
		test -z "$$(nm -u $$obj)" || (echo "ERROR: undefined symbols in $$obj"; exit 1); \
	done
	$(AUDITOR_BIN) asm --ring0-gate --strict $(RING0_OBJS)
	@for src in $(RING0_C_SRCS); do \
		out="$$("$(AUDITOR_BIN)" bug --check-nsw --strict $(AUDITOR_INC) "$$src")" || exit 1; \
		printf '%s\n' "$$out" | grep -Eq 'compiled=1 skipped=0 .* findings=0$$' || (echo "ERROR: Auditor NSW check failed on $$src: $$out" >&2 && exit 1); \
	done
	@echo '#include "info.h"' | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_RING0) -
	@echo '#include "info_superpos_ring0.h"' | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_RING0) -
	@echo '#include "info_superpos_ml_ring0.h"' | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_RING0) -
	@echo '#include "info_cond_ring0.h"' | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_RING0) -
	@echo '#include "info_orth_lifting_ring0.h"' | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_RING0) -
	@echo "[Gate 2] PASS (0 undef symbols, auditor asm --ring0-gate clean, auditor bug --check-nsw findings=0, C++20 clean)"

gate3-selftest: $(BUILD)/info
	@echo "[Gate 3] Running built-in 22-suite Ring-0 + cert selftest..."
	./$(BUILD)/info selftest
	@echo "[Gate 3] PASS"

gate4-cli-audit: $(BUILD)/info $(BUILD)/info_decomp
	@echo "[Gate 4] Auditing CLI & standalone decomp linkage (0 leanshared, 0 heap allocators)..."
	@for bin in $(BUILD)/info $(BUILD)/info_decomp; do \
		if [ "$(UNAME_S)" = "Darwin" ]; then \
			if otool -L $$bin | grep -qi 'leanshared'; then echo "ERROR: leanshared linked in $$bin"; exit 1; fi; \
		else \
			if ldd $$bin | grep -qi 'leanshared'; then echo "ERROR: leanshared linked in $$bin"; exit 1; fi; \
		fi; \
		if nm -u $$bin | grep -qE '[[:space:]]_?(malloc|free|calloc|realloc)([[:space:]@]|$$)'; then \
			echo "ERROR: heap allocator symbol linked in $$bin"; exit 1; \
		fi; \
	done
	@echo "[Gate 4] PASS (info + info_decomp clean, decomp size=$$(wc -c < $(BUILD)/info_decomp | tr -d ' ') B)"

gate5-oracle: $(BUILD)/test_info_oracle $(BUILD)/test_info_host
	@echo "[Gate 5] Running pure-C17 oracle + Auditor NSW/bug check on test suites..."
	./$(BUILD)/test_info_oracle
	@for src in tests/test_info_oracle.c tests/test_info_host.c; do \
		out="$$("$(AUDITOR_BIN)" bug --check-nsw --strict $(AUDITOR_INC) "$$src")" || exit 1; \
		printf '%s\n' "$$out" | grep -Eq 'compiled=1 skipped=0 .* findings=0$$' || (echo "ERROR: Auditor NSW check failed on $$src: $$out" >&2 && exit 1); \
	done
	@echo "[Gate 5] PASS (test_info_oracle + auditor bug --check-nsw findings=0)"

gate7-format:
	@echo "[Gate 7] Verifying clang-format compliance..."
	$(CLANG_FORMAT) --dry-run --Werror $(C_SOURCES)
	@echo "[Gate 7] PASS"

host-audit: $(BUILD)/libinfo_host.a
	@echo "[Host Audit] Auditing C++20 headers for libinfo_host.a..."
	@for hdr in info_cond_ring0.h info_sheaf.h info_bundle.h; do \
		echo "#include \"$$hdr\"" | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_HOST) - || exit 1; \
	done
	@echo "[Host Audit] PASS"

host-test: host-audit $(BUILD)/test_info_host
	@echo "[Host Test] Running libinfo_host.a unit & integration tests..."
	./$(BUILD)/test_info_host
	@echo "[Host Test] PASS"

orth-lifting-test: $(BUILD)/test_orth_lifting_ring0
	@echo "[OrthLifting Test] Checking Pure-Init Lean proof (0 .olean) + running C17 test..."
	$(LEAN) -DwarningAsError=true Info/OrthLiftingRing0.lean
	./$(BUILD)/test_orth_lifting_ring0
	@out="$$("$(AUDITOR_BIN)" bug --check-nsw --strict $(AUDITOR_INC) tests/test_orth_lifting_ring0.c)" || exit 1; \
	printf '%s\n' "$$out" | grep -Eq 'compiled=1 skipped=0 .* findings=0$$' || (echo "ERROR: Auditor NSW check failed on tests/test_orth_lifting_ring0.c: $$out" >&2 && exit 1)
	@echo "[OrthLifting Test] PASS"

test: gate3-selftest gate5-oracle host-test orth-lifting-test

verify-all: gate1-pod-abi gate2-ring0-audit gate3-selftest \
	gate4-cli-audit gate5-oracle host-test orth-lifting-test gate7-format
	@echo "================================================================"
	@echo "INFO v1.2.0 — ALL ZERO-PYTHON / ZERO-OLEAN GATES PASSED"
	@echo "================================================================"

verify: verify-all

fmt:
	$(CLANG_FORMAT) -i $(C_SOURCES)

clean:
	rm -rf $(BUILD)
