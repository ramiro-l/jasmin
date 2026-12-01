JASMINC=../../../jasminc

JAZZ=main.jazz
C_SRC=main.c

ASM_DIR=build/asm
OBJ_DIR=build/obj
OUT_TMP=build/out.txt
EXPECTED=expected.txt
EXPECTED_ASM=expected.asm

BIN=main.exe
JAZZ_ASM=$(ASM_DIR)/jasmin_main.s
C_ASM=$(ASM_DIR)/gcc_main.s

all:
	mkdir -p $(ASM_DIR) $(OBJ_DIR)
	$(JASMINC) -o $(JAZZ_ASM) $(JAZZ)
	gcc -S -O0 -o $(C_ASM) $(C_SRC)
	as -o $(OBJ_DIR)/$(JAZZ:.jazz=.o) $(JAZZ_ASM)
	gcc -c $(C_SRC) -o $(OBJ_DIR)/$(C_SRC:.c=_main.o)
	gcc -o $(BIN) $(OBJ_DIR)/$(JAZZ:.jazz=.o) $(OBJ_DIR)/$(C_SRC:.c=_main.o)

run: all
	./$(BIN)

check: all
	./$(BIN) > $(OUT_TMP)
	diff -u $(EXPECTED) $(OUT_TMP) && rm $(OUT_TMP)
	diff -u $(EXPECTED_ASM) $(JAZZ_ASM)

update-expected: all
	./$(BIN) > $(EXPECTED)
	cp $(JAZZ_ASM) $(EXPECTED_ASM)

clean:
	rm -rf build $(BIN)
