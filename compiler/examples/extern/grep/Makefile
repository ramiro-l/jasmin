JASMINC=../../../jasminc

JAZZ=main.jazz

ASM_DIR=build/asm
OBJ_DIR=build/obj
BIN=main.exe
JAZZ_ASM=$(ASM_DIR)/$(JAZZ:.jazz=.s)

all:
	mkdir -p $(ASM_DIR) $(OBJ_DIR)
	$(JASMINC) -o $(JAZZ_ASM) $(JAZZ)
	as -o $(OBJ_DIR)/$(JAZZ:.jazz=.o) $(JAZZ_ASM)
	gcc -o $(BIN) $(OBJ_DIR)/$(JAZZ:.jazz=.o)

run: all
	./$(BIN) reg main.jazz

check: all

clean:
	rm -rf build $(BIN)
