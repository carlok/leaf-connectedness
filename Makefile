# make setup    nauty and the Python environment, inside this folder
# make test     all gates (about a minute)
# make scan     exhaustive scans up to order 11 (about 15 minutes on 9 threads)
# make search   the skeleton search, orders 5 to 19; run times are in REPORT.md
# make certify  independent re-check of every shape of the search
JOBS  ?= 9
NAUTY := third_party/nauty2_9_3
SHA   := 9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b
PY    := .venv/bin/python

.PHONY: setup nauty venv build sat test scan search certify

setup: nauty venv

nauty: $(NAUTY)/geng
$(NAUTY)/geng:
	mkdir -p third_party
	curl -fsSL -o third_party/nauty2_9_3.tar.gz https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz
	echo "$(SHA)  third_party/nauty2_9_3.tar.gz" | shasum -a 256 -c
	tar xzf third_party/nauty2_9_3.tar.gz -C third_party
	cd $(NAUTY) && ./configure >/dev/null && $(MAKE) geng

venv:
	uv venv --python 3.14 .venv
	uv pip install --python $(PY) -r requirements.txt

build:
	cargo build --release --locked

# needs CaDiCaL's static library; set CADICAL_LIB to its folder if it is not Homebrew's
sat:
	cargo build --release --locked --features sat

test: sat
	cargo test --release --locked --features sat
	$(PY) -m pytest -q

scan: build
	for n in 5 6 7 8 9 10; do ./scan.sh h $$n 36 $(JOBS); done
	for n in 7 8 9 10 11; do ./scan.sh g $$n 90 $(JOBS); done
	./scan.sh hmax 11 180 $(JOBS)

search: sat
	for n in $$(seq 5 19); do ./cegar.sh $$n $(JOBS) 1000000; done

certify:
	for n in $$(seq 5 19); do ./certify.sh $$n $(JOBS); done
