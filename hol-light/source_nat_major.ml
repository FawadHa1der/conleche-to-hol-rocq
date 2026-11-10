(* A non-point Nat recursor result forces a natural-number major. Hence
   source preparation can be transported through the original last slot. *)
open Con_leche;;
open Set_model_nat;;
open Source_argument_point;;
open Source_nat_reduction;;
open Nat_iota;;
let SOURCE_NAT_MAJOR_NONPOINT = prove
 (`!S cval env phi rho d u m z s major. SetTheory S /\ NatInterpretation S env cval /\
   GradedDenoted S cval env(source_readAt d(mkAppN(EConst natRecName[u])[m;z;s;major]))phi rho /\
   ~(interp S cval env(source_readAt d(mkAppN(EConst natRecName[u])[m;z;s;major]))phi rho=st_pt S) ==>
   ~(interp S cval env(source_readAt d major)phi rho=st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`u:klevel`;
    `source_readAt d m`;`source_readAt d z`;`source_readAt d s`;`source_readAt d major`]NAT_REDEX_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(mkAppN(EConst natRecName[u])[m;z;s;major]))phi rho` THEN
    UNDISCH_TAC `~(interp S cval env(source_readAt d(mkAppN(EConst natRecName[u])[m;z;s;major]))phi rho=st_pt S)` THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;MAP;SOURCE_READ_AT;SOURCE_CLOSEN] THEN MESON_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPEC `st_core S`C_PT_NOT_MEM_OMEGA) THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem;GSYM st_pt;GSYM st_omega] THEN ASM_MESON_TAC[]);;
let SOURCE_NAT_MAJOR_RED = prove
 (`!S cval env phi d u m z s major prepared. SetTheory S /\ NatInterpretation S env cval /\
   source_redClaim S cval env phi d major prepared ==>
   source_redClaim S cval env phi d(mkAppN(EConst natRecName[u])[m;z;s;major])
     (mkAppN(EConst natRecName[u])[m;z;s;prepared])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[mkAppN] THEN
  MATCH_MP_TAC SOURCE_RED_ARGUMENT_NONPOINT THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[mkAppN]SOURCE_NAT_MAJOR_NONPOINT) THEN
  MAP_EVERY EXISTS_TAC[`u:klevel`;`m:kexpr`;`z:kexpr`;`s:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_nat_major_theorems = [
 "SOURCE_NAT_MAJOR_NONPOINT",SOURCE_NAT_MAJOR_NONPOINT;
 "SOURCE_NAT_MAJOR_RED",SOURCE_NAT_MAJOR_RED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NAT MAJOR VERIFIED] %s\n%!" name)source_nat_major_theorems;;
