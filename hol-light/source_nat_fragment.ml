(* Every actual recurrence side lies in the monomorphic shallow fragment. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Source_io;;
open Source_nat_context;;
open Source_nat_equations;;
let SOURCE_NAT_FRAGMENT = new_recursive_definition expr_RECURSION
 `(!i. source_natFragment(EBVar i) <=> F) /\
  (!i ty. source_natFragment(EFVar i ty) <=> i<2 /\ ty=EConst natName []) /\
  (!u. source_natFragment(ESort u) <=> F) /\
  (!c us. source_natFragment(EConst c us) <=> us=[]) /\
  (!f a. source_natFragment(EApp f a) <=> source_natFragment f /\ source_natFragment a) /\
  (!A b. source_natFragment(ELam A b) <=> F) /\
  (!A B. source_natFragment(EForall A B) <=> F) /\
  (!A v b. source_natFragment(ELet A v b) <=> F) /\
  (!l. source_natFragment(ELit l) <=> F) /\
  (!s i e. source_natFragment(EProj s i e) <=> F)`;;
let SOURCE_NAT_FRAGMENT_FRAME = prove
 (`!e. source_natFragment e ==> source_frame 2 e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_FRAGMENT] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND;
      SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM; PAIR_EQ] THEN MESON_TAC[SOURCE_BVARBOUND];
    DISCH_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND];
    MESON_TAC[SOURCE_FRAME_APP]]);;
let SOURCE_NAT_FRAGMENT_LEAVES = prove
 (`!e. source_natFragment e ==> source_natLeaves e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NAT_FRAGMENT; SOURCE_NAT_LEAVES; SOURCE_FVARLEAVES; MEM; MEM_APPEND; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FVARLEAVES; MEM] THEN ASM_MESON_TAC[SOURCE_FVARLEAVES; MEM]);;
let SOURCE_NAT_EQUATIONS_FRAGMENT = prove
 (`!c. ALL(\ab. source_natFragment(FST ab) /\ source_natFragment(SND ab))(source_natOpEquations 0 c)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_EQUATIONS; LET_DEF; LET_END_DEF] THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[ALL; FST; SND; SOURCE_NAT_AP1; SOURCE_NAT_AP2; SOURCE_NAT_FRAGMENT] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NAT_EQUATION_SHAPES = prove
 (`!c ab. MEM ab (source_natOpEquations 0 c) ==>
   source_frame 2 (FST ab) /\ source_frame 2 (SND ab) /\ source_natLeaves(FST ab) /\ source_natLeaves(SND ab)`,
  MESON_TAC[SOURCE_NAT_EQUATIONS_FRAGMENT; SOURCE_NAT_FRAGMENT_FRAME; SOURCE_NAT_FRAGMENT_LEAVES; GSYM ALL_MEM]);;
let source_nat_fragment_theorems = [
 "SOURCE_NAT_FRAGMENT_FRAME",SOURCE_NAT_FRAGMENT_FRAME;
 "SOURCE_NAT_FRAGMENT_LEAVES",SOURCE_NAT_FRAGMENT_LEAVES;
 "SOURCE_NAT_EQUATIONS_FRAGMENT",SOURCE_NAT_EQUATIONS_FRAGMENT;
 "SOURCE_NAT_EQUATION_SHAPES",SOURCE_NAT_EQUATION_SHAPES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT FRAGMENT VERIFIED] %s\n%!" name) source_nat_fragment_theorems;;
