(* Missing holes in telescope domains, while the final constructor result
   may still contain its own inductive hole. *)
open Con_leche;;
open Source_gap_operations;;
let SOURCE_PI_DOMAINS_GAP = new_recursive_definition expr_RECURSION
 `(!p i. source_piDomainsGap p(EBVar i) <=> T) /\
  (!p i ty. source_piDomainsGap p(EFVar i ty) <=> T) /\
  (!p u. source_piDomainsGap p(ESort u) <=> T) /\ (!p n us. source_piDomainsGap p(EConst n us) <=> T) /\
  (!p f a. source_piDomainsGap p(EApp f a) <=> T) /\ (!p A b. source_piDomainsGap p(ELam A b) <=> T) /\
  (!p A b. source_piDomainsGap p(EForall A b) <=> source_depthGap p A /\ source_piDomainsGap p b) /\
  (!p A v b. source_piDomainsGap p(ELet A v b) <=> T) /\ (!p l. source_piDomainsGap p(ELit l) <=> T) /\
  (!p sn i e. source_piDomainsGap p(EProj sn i e) <=> T)`;;
let SOURCE_GAP_PI_DOMAINS = prove
 (`!e p. source_depthGap p e ==> source_piDomainsGap p e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_DEPTH_GAP;SOURCE_PI_DOMAINS_GAP] THEN MESON_TAC[]);;
let SOURCE_PI_DOMAINS_GAP_INSTANTIATE = prove
 (`!e p v k. source_piDomainsGap p e /\ source_depthGap p v ==> source_piDomainsGap p(source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMAINS_GAP;SOURCE_INST1] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PI_DOMAINS_GAP]) THEN
  ASM_MESON_TAC[SOURCE_GAP_INSTANTIATE;SOURCE_GAP_PI_DOMAINS]);;
let SOURCE_PI_DOMAINS_GAP_OPEN = prove
 (`!p d A B. p<d /\ source_piDomainsGap p(EForall A B) ==>
   source_piDomainsGap p(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PI_DOMAINS_GAP] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_PI_DOMAINS_GAP_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_DEPTH_GAP] THEN ASM_MESON_TAC[LT_REFL]);;
let source_domain_gaps_theorems=[
 "SOURCE_GAP_PI_DOMAINS",SOURCE_GAP_PI_DOMAINS;
 "SOURCE_PI_DOMAINS_GAP_INSTANTIATE",SOURCE_PI_DOMAINS_GAP_INSTANTIATE;
 "SOURCE_PI_DOMAINS_GAP_OPEN",SOURCE_PI_DOMAINS_GAP_OPEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE DOMAIN GAPS VERIFIED] %s\n%!" name)source_domain_gaps_theorems;;
