JASMINC=../../../jasminc

JAZZ=main.jazz

ASM_DIR=build/asm
OBJ_DIR=build/obj
OUT_TMP=build/out.txt
EXPECTED=expected.txt

BIN=main.exe
ASM=$(ASM_DIR)/$(JAZZ:.jazz=.s)

.PHONY: all run symbol check-symbol check clean

all:
	mkdir -p $(ASM_DIR) $(OBJ_DIR)
	$(JASMINC) -o $(ASM) $(JAZZ)
	as -o $(OBJ_DIR)/$(JAZZ:.jazz=.o) $(ASM)
	gcc -o $(BIN) $(OBJ_DIR)/$(JAZZ:.jazz=.o)

run: all
	./$(BIN)

# Show the symbol emitted for every extern call: it must be `printf`.
symbol: all
	@echo "extern call symbols:"; \
	grep -oE 'call[[:space:]]+[A-Za-z_][A-Za-z0-9_]*' $(ASM) | awk '{print $$2}' | sort -u

# Guard: every extern call must target the C symbol `printf` (no mangled names).
check-symbol: all
	@bad=$$(grep -oE 'call[[:space:]]+[A-Za-z_][A-Za-z0-9_]*' $(ASM) | awk '{print $$2}' | sort -u | grep -vx 'printf'); \
	if [ -n "$$bad" ]; then echo "FAIL: unexpected extern symbol(s): $$bad"; exit 1; fi; \
	if grep -qE 'call[[:space:]]+printf' $(ASM); then \
	  echo "OK: all extern calls go to 'printf'"; \
	else echo "FAIL: no 'call printf' found"; exit 1; fi

check: all check-symbol
	./$(BIN) > $(OUT_TMP)
	diff -u $(EXPECTED) $(OUT_TMP) && rm $(OUT_TMP)

clean:
	rm -rf build $(BIN)
