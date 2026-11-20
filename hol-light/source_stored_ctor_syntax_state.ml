(* Syntax coverage survives semantic extensions because its only live
   component is the exact constructor lookup. The canonical reading stays
   in the original frozen environment, including after new declarations. *)
open Con_leche;;
open Source_stored_ctor_syntax;;
let SOURCE_LFP_CTOR_SYNTAX_COVERAGE = new_definition
 `source_lfpCtorSyntaxCoverage env blocks <=> !D. MEM D blocks ==> source_lfpCtorSyntax D env`;;
let SOURCE_LFP_CTOR_SYNTAX_EMPTY = prove
 (`!env. source_lfpCtorSyntaxCoverage env []`,
  REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE;MEM]);;
let SOURCE_LFP_CTOR_SYNTAX_COVERAGE_EXTEND = prove
 (`!env next blocks. source_lfpCtorSyntaxCoverage env blocks /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpCtorSyntaxCoverage next blocks`,
  REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE] THEN MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_EXTEND]);;
let SOURCE_LFP_CTOR_SYNTAX_COVERAGE_RETAINED = prove
 (`!env cval next nextval blocks. source_lfpCtorSyntaxCoverage env blocks /\
   source_retainedNames cval env nextval next ==> source_lfpCtorSyntaxCoverage next blocks`,
  REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE] THEN MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_RETAINED]);;
let SOURCE_LFP_CTOR_SYNTAX_APPEND = prove
 (`!env blocks D. source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorSyntax D env ==>
   source_lfpCtorSyntaxCoverage env(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let source_stored_ctor_syntax_state_theorems=[
 "SOURCE_LFP_CTOR_SYNTAX_EMPTY",SOURCE_LFP_CTOR_SYNTAX_EMPTY;
 "SOURCE_LFP_CTOR_SYNTAX_COVERAGE_EXTEND",SOURCE_LFP_CTOR_SYNTAX_COVERAGE_EXTEND;
 "SOURCE_LFP_CTOR_SYNTAX_COVERAGE_RETAINED",SOURCE_LFP_CTOR_SYNTAX_COVERAGE_RETAINED;
 "SOURCE_LFP_CTOR_SYNTAX_APPEND",SOURCE_LFP_CTOR_SYNTAX_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR SYNTAX STATE VERIFIED] %s\n%!" name)source_stored_ctor_syntax_state_theorems;;
