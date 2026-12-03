(* Executed literal guards check every raw literal dependency in the current
   environment, independently of any semantic denotation. *)
open Con_leche;;
open Source_literals;;
open Source_literal_checked;;
open Source_declaration_checks;;
let SOURCE_OPT_GUARD_RESOLVED = prove
 (`!env n p. source_optGuard p(Env_find env n) ==> source_resolved env n`,
  REWRITE_TAC[SOURCE_OPT_GUARD_SPEC;SOURCE_RESOLVED] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_LITERAL_GUARD_NAMES = prove
 (`!lit env. source_literalGuard env lit ==> ALL(source_resolved env)(source_literalNames lit)`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LITERAL_GUARD;SOURCE_LITERAL_NAMES;SOURCE_STR_SUPPORTED;SOURCE_NAT_SUPPORTED;ALL] THEN
  MESON_TAC[SOURCE_OPT_GUARD_RESOLVED]);;
let source_literal_guard_names_theorems=[
 "SOURCE_OPT_GUARD_RESOLVED",SOURCE_OPT_GUARD_RESOLVED;
 "SOURCE_LITERAL_GUARD_NAMES",SOURCE_LITERAL_GUARD_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LITERAL GUARD NAMES VERIFIED] %s\n%!" name)source_literal_guard_names_theorems;;
