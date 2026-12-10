"""Adapt preserved tests to V2's dir_fd syscall contract, without running them."""
from pathlib import Path

HERE=Path(__file__).resolve().parent
V1=HERE.parent/'hol-stage2-artifact-observer-source-v1'

memory=(V1/'test_artifact_observer_v1.py').read_text().replace('hol_stage2_artifact_observer_v1.py','hol_stage2_artifact_observer_v2.py')
memory=memory.replace("    def lstat(self,path):\n        self.event('lstat',path);return self.stat(self.nodes[self.canonical(path,False)])\n\n    def readlink(self,path):\n        self.event('readlink',path);return self.nodes[self.canonical(path,False)]['target']", """    def component(self,path,dir_fd):
        assert dir_fd in self.fds and '/'not in path and path not in('.','..')
        assert self.fds[dir_fd]['node']['kind']==stat.S_IFDIR
        return str(PurePosixPath(self.fds[dir_fd]['path'])/path)

    def lstat(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.event('lstat',full);return self.stat(self.nodes[full])

    def readlink(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.event('readlink',full);return self.nodes[full]['target']""")
with(HERE/'test_artifact_observer_v2.py').open('x')as f:f.write(memory)

owned=(V1/'test_artifact_observer_owned_files_v1.py').read_text().replace('hol_stage2_artifact_observer_v1.py','hol_stage2_artifact_observer_v2.py')
owned=owned.replace("    def lstat(self,path):\n        self.permitted(path,True);self.calls.append(('lstat',path));return self.real.lstat(path)\n\n    def readlink(self,path):\n        self.permitted(path);self.calls.append(('readlink',path));target=self.real.readlink(path)","""    def component(self,path,dir_fd):
        assert dir_fd in self.fds and '/'not in path and path not in('.','..')
        return str(PurePosixPath(self.fds[dir_fd])/path)

    def lstat(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.permitted(full,True);self.calls.append(('lstat',full));return self.real.lstat(path,dir_fd=dir_fd)

    def readlink(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.permitted(full);self.calls.append(('readlink',full));target=self.real.readlink(path,dir_fd=dir_fd)
        path=full""")
with(HERE/'test_artifact_observer_owned_files_v2.py').open('x')as f:f.write(owned)

review=(V1/'independent-review-parser-v1/test_observer_independent_initial_v2.py').read_text()
review=review.replace('Independent SOURCE review:','Author regression adaptation of preserved independent V1 SOURCE review:')
review=review.replace('CLOUD=HERE.parents[2]','CLOUD=HERE.parents[1]')
review=review.replace("SOURCE=HERE/'observer-source-reviewed-initial-v1.py'","SOURCE=CLOUD/'hol_stage2_artifact_observer_v2.py'")
review=review.replace("HERE/'memory-fixture-source-v1.py'","HERE/'test_artifact_observer_v2.py'")
review=review.replace("    def lstat(self,path):\n        self.allow(path,True);self.calls.append(('lstat',path));return self.os.lstat(path)\n\n    def readlink(self,path):\n        self.allow(path);self.calls.append(('readlink',path));return self.os.readlink(path)","""    def component(self,path,dir_fd):
        assert dir_fd in self.fds and '/'not in path and path not in('.','..')
        return str(PurePosixPath(self.fds[dir_fd])/path)

    def lstat(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.allow(full,True);self.calls.append(('lstat',full));return self.os.lstat(path,dir_fd=dir_fd)

    def readlink(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.allow(full);self.calls.append(('readlink',full));return self.os.readlink(path,dir_fd=dir_fd)""")
review=review.replace("        def guarded_lstat(path):\n            actual=fs.canonical(path,False)","        def guarded_lstat(path,dir_fd=None):\n            actual=fs.component(path,dir_fd)")
review=review.replace('return original(path)','return original(path,dir_fd=dir_fd)')
with(HERE/'test_preserved_blocker_regressions_v2.py').open('x')as f:f.write(review)
print('Created 17 inherited memory, 7 inherited owned-file, and 9 adapted prior-review tests; no test executed.')
