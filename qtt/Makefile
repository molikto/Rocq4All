all: coq

_RocqProject: _RocqProject.in metarocq-config
	cat metarocq-config > _RocqProject
	cat _RocqProject.in >> _RocqProject

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

coq: Makefile.rocq
	$(MAKE) -f Makefile.rocq

clean:
	if [ -f Makefile.rocq ]; then $(MAKE) -f Makefile.rocq clean; fi

mrproper: clean
	rm -f Makefile.rocq Makefile.rocq.conf _RocqProject metarocq-config

.PHONY: all coq clean mrproper
