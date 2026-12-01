#!/usr/bin/env python3
"""Connect actual pre_front_run execution to the complete original input frontend."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLInputView AguaLInputExecution AguaCheckerSourceData AguaCheckerSourceProgram AguaCheckerPreludeInputSpecialization.
Import ListNotations AguaL AguaLInputView AguaLInputExecution.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram AguaCheckerSourceData0010 exec invoke.
Theorem checker_prelude_frontend_execution fuel args s returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pre_front_run"args s=Ok(returned,final)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"args(inputState 243 AguaCheckerSourceData0010 s)=
 Ok(returned,inputState 243 AguaCheckerSourceData0010 final).
Proof.
 intro Run;apply(input_call_execution 243 AguaCheckerSourceData0010 checkerPreludeRename checkerPreludeInputNames
 AguaCheckerSourceProgram AguaCheckerSourceProgram fuel "front_run"args s returned final
 checker_prelude_specialization_closed checker_prelude_root_member).
 rewrite checker_prelude_root_name;exact Run.
Qed.
Print Assumptions checker_prelude_frontend_execution.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPreludeInputExecution.v').write_text(TEXT)
 print('Generated complete actual prelude frontend execution as the original input interpreter on literal-ROM input.')
if __name__=='__main__':main()
