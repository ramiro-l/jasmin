DIRS := $(patsubst %/Makefile,%,$(wildcard */Makefile))

.PHONY: global all check clean update-expected

global: all check

all:
	@total=0; ok=0; fail=0; \
	echo ""; \
	for d in $(DIRS); do \
	  total=$$((total + 1)); \
	  output=$$( $(MAKE) -s -C $$d all 2>&1 ); \
	  if [ $$? -eq 0 ]; then \
	    ok=$$((ok + 1)); \
	    printf '  [ COMPILE OK ]    %s\n' "$$d"; \
	  else \
	    fail=$$((fail + 1)); \
	    printf '  [ COMPILE FAIL ]  %s\n' "$$d"; \
	    printf '%s\n' "$$output" | sed 's/^/            /'; \
	  fi; \
	done; \
	echo ""; \
	printf '  >  TOTAL=%s  OK=%s  FAIL=%s\n' "$$total" "$$ok" "$$fail"; \
	echo ""

check:
	@total=0; ok=0; fail=0; \
	echo ""; \
	for d in $(DIRS); do \
	  total=$$((total + 1)); \
	  output=$$( $(MAKE) -s -C $$d check 2>&1 ); \
	  if [ $$? -eq 0 ] && [ -z "$$output" ]; then \
	    ok=$$((ok + 1)); \
	    printf '  [ CHECK OK ]      %s\n' "$$d"; \
	  else \
	    fail=$$((fail + 1)); \
	    printf '  [ CHECK FAIL ]    %s\n' "$$d"; \
	    printf '%s\n' "$$output" | sed 's/^/            /'; \
	  fi; \
	done; \
	echo ""; \
	printf '  >  TOTAL=%s  OK=%s  FAIL=%s\n' "$$total" "$$ok" "$$fail"; \
	echo ""

update-expected:
	@fail=0; skipped=""; \
	for d in $(DIRS); do \
	  if $(MAKE) -s -C $$d -n update-expected >/dev/null 2>&1; then \
	    $(MAKE) -s -C $$d update-expected || fail=1; \
	  else \
	    skipped="$$skipped $$d"; \
	  fi; \
	done; \
	if [ -n "$$skipped" ]; then \
	  printf '  >  no expected output, compiled only:%s\n' "$$skipped"; \
	fi; \
	exit $$fail

clean:
	@for d in $(DIRS); do $(MAKE) -s -C $$d clean; done
