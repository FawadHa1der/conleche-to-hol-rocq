(* Retained former syntax is independent of carrier membership.  In
   particular, dependent telescope domains are never inverted from a
   semantic function-space membership proof. *)
open Con_leche;;
open Source_stored_lfp_data;;
open Source_former_parameters;;
open Source_checked_former;;
let SOURCE_LFP_FORMER_ENTRY = new_definition
 `source_lfpFormerEntry D env m n cv caps <=>
   Env_find env n=SOME(CIIndAll cv caps) /\ cv_name cv=n /\
   caps_all caps=source_lfpNames D /\ caps_nparams caps=LENGTH(source_lfpParams D) /\
   caps_ctors caps=source_lfpCtorNames D m /\
   source_lfpOwnParams D m=source_formerParameters(LENGTH(source_lfpParams D))cv /\
   source_lfpIndices D m=source_formerIndices(LENGTH(source_lfpParams D))cv /\
   LENGTH(source_lfpOwnParams D m)=LENGTH(source_lfpParams D) /\
   source_mkPis(source_lfpOwnParams D m)(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))=cv_type cv /\
   (!phi. Level_eval phi(source_formerSort cv)=source_lfpLevel D phi) /\
   source_closedWithParams(cv_lparams cv)(cv_type cv) /\ source_nameNodup(cv_lparams cv) /\
   source_constsResolve(source_lfpFrozenEnv D)(cv_type cv)`;;
let SOURCE_LFP_FORMER_SYNTAX = new_definition
 `source_lfpFormerSyntax D env <=> !m n.
   source_nthOption(source_lfpNames D)m=SOME n ==> ?cv caps. source_lfpFormerEntry D env m n cv caps`;;
let SOURCE_LFP_LEVEL_PARAMS = new_definition
 `source_lfpLevelParams D env <=> !m n.
   source_nthOption(source_lfpNames D)m=SOME n ==> ?cv caps.
   Env_find env n=SOME(CIIndAll cv caps) /\ cv_lparams cv=source_lfpLparams D`;;
let SOURCE_LFP_FORMER_ENTRY_EXTEND = prove
 (`!D env next m n cv caps. source_lfpFormerEntry D env m n cv caps /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpFormerEntry D next m n cv caps`,
  REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN MESON_TAC[]);;
let SOURCE_LFP_FORMER_SYNTAX_EXTEND = prove
 (`!D env next. source_lfpFormerSyntax D env /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpFormerSyntax D next`,
  REWRITE_TAC[SOURCE_LFP_FORMER_SYNTAX] THEN MESON_TAC[SOURCE_LFP_FORMER_ENTRY_EXTEND]);;
let SOURCE_LFP_FORMER_SYNTAX_LOOKUP = prove
 (`!D env m n cv caps. source_lfpFormerSyntax D env /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   source_lfpFormerEntry D env m n cv caps`,
  REWRITE_TAC[SOURCE_LFP_FORMER_SYNTAX] THEN
  MESON_TAC[SOURCE_LFP_FORMER_ENTRY;injectivity "option";injectivity "constant_info"]);;
let SOURCE_LFP_LEVEL_PARAMS_EXTEND = prove
 (`!D env next. source_lfpLevelParams D env /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpLevelParams D next`,
  REWRITE_TAC[SOURCE_LFP_LEVEL_PARAMS] THEN MESON_TAC[]);;
let SOURCE_LFP_LEVEL_PARAMS_LOOKUP = prove
 (`!D env m n cv caps. source_lfpLevelParams D env /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   cv_lparams cv=source_lfpLparams D`,
  REWRITE_TAC[SOURCE_LFP_LEVEL_PARAMS] THEN MESON_TAC[injectivity "option";injectivity "constant_info"]);;
let source_stored_lfp_signature_theorems=[
 "SOURCE_LFP_FORMER_ENTRY_EXTEND",SOURCE_LFP_FORMER_ENTRY_EXTEND;
 "SOURCE_LFP_FORMER_SYNTAX_EXTEND",SOURCE_LFP_FORMER_SYNTAX_EXTEND;
 "SOURCE_LFP_FORMER_SYNTAX_LOOKUP",SOURCE_LFP_FORMER_SYNTAX_LOOKUP;
 "SOURCE_LFP_LEVEL_PARAMS_EXTEND",SOURCE_LFP_LEVEL_PARAMS_EXTEND;
 "SOURCE_LFP_LEVEL_PARAMS_LOOKUP",SOURCE_LFP_LEVEL_PARAMS_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP SIGNATURE VERIFIED] %s\n%!" name)source_stored_lfp_signature_theorems;;
