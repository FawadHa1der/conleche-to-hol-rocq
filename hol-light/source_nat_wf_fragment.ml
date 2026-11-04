(* Syntactic invariants of the actual polymorphic-Eq WF statements. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Source_io;;
open Source_nat_context;;
open Source_nat_equations;;
open Source_nat_wf_statements;;
let SOURCE_WF_FRAGMENT = new_recursive_definition expr_RECURSION
 `(!i. source_wfFragment(EBVar i) <=> F) /\
  (!i ty. source_wfFragment(EFVar i ty) <=> i<2 /\ ty=EConst natName []) /\
  (!u. source_wfFragment(ESort u) <=> F) /\
  (!c us. source_wfFragment(EConst c us) <=> T) /\
  (!f a. source_wfFragment(EApp f a) <=> source_wfFragment f /\ source_wfFragment a) /\
  (!A b. source_wfFragment(ELam A b) <=> F) /\
  (!A B. source_wfFragment(EForall A B) <=> F) /\
  (!A v b. source_wfFragment(ELet A v b) <=> F) /\
  (!l. source_wfFragment(ELit l) <=> F) /\
  (!s i e. source_wfFragment(EProj s i e) <=> F)`;;
let SOURCE_WF_SELF_FRAGMENT = new_recursive_definition expr_RECURSION
 `(!n i. source_wfSelfFragment n(EBVar i) <=> F) /\
  (!n i ty. source_wfSelfFragment n(EFVar i ty) <=> T) /\
  (!n u. source_wfSelfFragment n(ESort u) <=> T) /\
  (!n c us. source_wfSelfFragment n(EConst c us) <=> c=n ==> us=[]) /\
  (!n f a. source_wfSelfFragment n(EApp f a) <=> source_wfSelfFragment n f /\ source_wfSelfFragment n a) /\
  (!n A b. source_wfSelfFragment n(ELam A b) <=> F) /\
  (!n A B. source_wfSelfFragment n(EForall A B) <=> F) /\
  (!n A v b. source_wfSelfFragment n(ELet A v b) <=> F) /\
  (!n l. source_wfSelfFragment n(ELit l) <=> F) /\
  (!n s i e. source_wfSelfFragment n(EProj s i e) <=> F)`;;
let SOURCE_WF_FRAGMENT_FRAME = prove
 (`!e. source_wfFragment e ==> source_frame 2 e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_FRAGMENT] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND;
      SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM; PAIR_EQ] THEN MESON_TAC[SOURCE_BVARBOUND];
    MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND];
    MESON_TAC[SOURCE_FRAME_APP]]);;
let SOURCE_WF_FRAGMENT_LEAVES = prove
 (`!e. source_wfFragment e ==> source_natLeaves e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_WF_FRAGMENT; SOURCE_NAT_LEAVES; SOURCE_FVARLEAVES; MEM; MEM_APPEND; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FVARLEAVES; MEM] THEN ASM_MESON_TAC[SOURCE_FVARLEAVES; MEM]);;
let SOURCE_WF_STATEMENT_FRAGMENTS = prove
 (`!c. MEM c source_natWfNames ==>
   ALL(\st. ALL(\e. source_wfFragment e /\ source_wfSelfFragment c e)(FST st) /\
     source_wfFragment(SND st) /\ source_wfSelfFragment c(SND st))(source_divModCertStmts c)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC(SOURCE_WF_STATEMENTS::LET_DEF::LET_END_DEF::SOURCE_NAT_AP1::SOURCE_NAT_AP2::SOURCE_NAT_EQ::
    SOURCE_WF_FRAGMENT::SOURCE_WF_SELF_FRAGMENT::ALL::FST::SND::eqName::natName::source_native_name_rewrites) THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_WF_STATEMENT_SHAPES = prove
 (`!c st. MEM c source_natWfNames /\ MEM st(source_divModCertStmts c) ==>
   ALL(\e. source_frame 2 e /\ source_natLeaves e /\ source_wfSelfFragment c e)(FST st) /\
   source_frame 2(SND st) /\ source_natLeaves(SND st) /\ source_wfSelfFragment c(SND st) /\
   (LENGTH(FST st)=1 \/ LENGTH(FST st)=2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `c:kname` SOURCE_WF_STATEMENT_FRAGMENTS) THEN ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
  MP_TAC(SPEC `c:kname` SOURCE_WF_HYPOTHESIS_COUNTS) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  ASM_MESON_TAC[SOURCE_WF_FRAGMENT_FRAME; SOURCE_WF_FRAGMENT_LEAVES]);;
let source_nat_wf_fragment_theorems = [
 "SOURCE_WF_FRAGMENT_FRAME",SOURCE_WF_FRAGMENT_FRAME;
 "SOURCE_WF_FRAGMENT_LEAVES",SOURCE_WF_FRAGMENT_LEAVES;
 "SOURCE_WF_STATEMENT_FRAGMENTS",SOURCE_WF_STATEMENT_FRAGMENTS;
 "SOURCE_WF_STATEMENT_SHAPES",SOURCE_WF_STATEMENT_SHAPES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF FRAGMENT VERIFIED] %s\n%!" name) source_nat_wf_fragment_theorems;;
