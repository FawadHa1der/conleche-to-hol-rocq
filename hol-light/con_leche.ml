(* ========================================================================= *)
(* con_leche.ml: Checker development with constructed set foundations *)
(*               Proof to HOL Light                                          *)
(*                                                                           *)
(* Ported from: https://github.com/leanprover/con-leche                      *)
(*   - ConLeche/Model/SetTheory.lean, TwoRegime.lean, & LfpSet.lean          *)
(*   - ConLeche/Kernel/Name.lean, Level.lean, Expr.lean, ExprOps.lean,       *)
(*     Env.lean, Judge.lean, Checker.lean, CheckDecl.lean                    *)
(*   - ConLeche/Model/Denotes.lean, Interp.lean, Soundness.lean,             *)
(*     Fold.lean, Capstone.lean                                              *)
(*   - ConLeche/Cached/Installed.lean & Verify/Cached/MainC.lean             *)
(*   - ConLeche/Frontend/ExportC.lean, Prepare.lean, & Accepts.lean          *)
(*   - ConLeche/Verify/Frontend/FalseLines.lean, ApplyLine.lean,             *)
(*     & FileFalse.lean                                                      *)
(*   - ConLeche/MainTheorem.lean & Challenge.lean                            *)
(* ========================================================================= *)

(* Helper tacticals for case splitting on sum, prod, and option *)
let SUM_CASES_TAC tm =
  MP_TAC (ISPEC tm (cases "sum")) THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

let PROD_CASES_TAC tm =
  MP_TAC (ISPEC tm (cases "prod")) THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

let OPTION_CASES_TAC tm =
  MP_TAC (ISPEC tm (cases "option")) THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* 1. Set Theory Interface (`SetTheory`), Two-Regime Function Spaces,        *)
(*    and Least Fixed Points (`LfpSet`)                                      *)
(*    Ported from ConLeche/Model/SetTheory.lean, TwoRegime.lean, LfpSet.lean *)
(* ------------------------------------------------------------------------- *)

include Checker_foundation;;

(* Section 1B: Least Fixed Points Inside the Set Theory (`LfpSet`) *)
let InUniv = new_definition
  `InUniv S n (W : 'i -> V) <=> (!i:'i. st_mem S (W i) (st_tg S n))`;;

let FamLe = new_definition
  `FamLe S (W : 'i -> V) (W' : 'i -> V) <=> (!i:'i. st_Sub S (W i) (W' i))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] FAMLE_REFL\n%!";;
let FAMLE_REFL = prove
 (`!S (W : 'i -> V). FamLe S W W`,
  REWRITE_TAC[FamLe; ST_SUB_REFL]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] FAMLE_TRANS\n%!";;
let FAMLE_TRANS = prove
 (`!S (W : 'i -> V) W' W''.
     FamLe S W W' /\ FamLe S W' W'' ==> FamLe S W W''`,
  REWRITE_TAC[FamLe] THEN MESON_TAC[ST_SUB_TRANS]);;

let IsClosedFam = new_definition
  `IsClosedFam S n (Phi : ('i -> V) -> 'i -> V) (W : 'i -> V) <=>
     InUniv S n W /\ FamLe S (Phi W) W`;;

let MonoFam = new_definition
  `MonoFam S n (Phi : ('i -> V) -> 'i -> V) <=>
     (!W W'. InUniv S n W /\ InUniv S n W' /\ FamLe S W W'
             ==> FamLe S (Phi W) (Phi W'))`;;

let MapsFam = new_definition
  `MapsFam S n (Phi : ('i -> V) -> 'i -> V) <=>
     (!W. InUniv S n W ==> InUniv S n (Phi W))`;;

let lfpFamSet = new_definition
  `lfpFamSet S n (Phi : ('i -> V) -> 'i -> V) (L0 : 'i -> V) (i : 'i) =
     st_sep S (L0 i) (\x. !X. IsClosedFam S n Phi X ==> st_mem S x (X i))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MEM_LFPFAMSET\n%!";;
let MEM_LFPFAMSET = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0 i x.
     SetTheory S /\ IsClosedFam S n Phi L0
     ==> (st_mem S x (lfpFamSet S n Phi L0 i) <=>
          (!X. IsClosedFam S n Phi X ==> st_mem S x (X i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lfpFamSet] THEN
  ASM_SIMP_TAC[ST_MEM_SEP] THEN ASM_MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LFPFAMSET_LEAST\n%!";;
let LFPFAMSET_LEAST = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0 X.
     SetTheory S /\ IsClosedFam S n Phi L0 /\ IsClosedFam S n Phi X
     ==> FamLe S (lfpFamSet S n Phi L0) X`,
  REWRITE_TAC[FamLe; st_Sub] THEN MESON_TAC[MEM_LFPFAMSET]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LFPFAMSET_MEM\n%!";;
let LFPFAMSET_MEM = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0.
     SetTheory S /\ IsClosedFam S n Phi L0
     ==> InUniv S n (lfpFamSet S n Phi L0)`,
  REWRITE_TAC[IsClosedFam; InUniv; lfpFamSet] THEN
  MESON_TAC[ST_SEP_MEM_TG]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LFPFAMSET_CLOSED\n%!";;
let LFPFAMSET_CLOSED = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0.
     SetTheory S /\ IsClosedFam S n Phi L0 /\ MonoFam S n Phi
     ==> FamLe S (Phi (lfpFamSet S n Phi L0)) (lfpFamSet S n Phi L0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FamLe; st_Sub] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`; `i:'i`; `z:V`]
            MEM_LFPFAMSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`; `X:'i->V`]
            LFPFAMSET_LEAST) THEN
  MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`]
            LFPFAMSET_MEM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `MonoFam S n (Phi:('i->V)->'i->V)` THEN
  REWRITE_TAC[MonoFam] THEN
  DISCH_THEN (MP_TAC o SPECL [`lfpFamSet S n (Phi:('i->V)->'i->V) L0`; `X:'i->V`]) THEN
  UNDISCH_TAC `IsClosedFam S n (Phi:('i->V)->'i->V) X` THEN
  REWRITE_TAC[IsClosedFam] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `FamLe S (Phi X) (X:'i->V)` THEN
  REWRITE_TAC[FamLe; st_Sub] THEN ASM_SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LFPFAMSET_FIXED\n%!";;
let LFPFAMSET_FIXED = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0.
     SetTheory S /\ IsClosedFam S n Phi L0 /\ MonoFam S n Phi /\ MapsFam S n Phi
     ==> FamLe S (lfpFamSet S n Phi L0) (Phi (lfpFamSet S n Phi L0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LFPFAMSET_LEAST THEN
  ASM_REWRITE_TAC[IsClosedFam] THEN CONJ_TAC THENL
  [MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`] LFPFAMSET_MEM) THEN
   UNDISCH_TAC `MapsFam S n (Phi:('i->V)->'i->V)` THEN
   REWRITE_TAC[MapsFam] THEN ASM_SIMP_TAC[];
   MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`] LFPFAMSET_MEM) THEN
   MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`] LFPFAMSET_CLOSED) THEN
   UNDISCH_TAC `MapsFam S n (Phi:('i->V)->'i->V)` THEN
   UNDISCH_TAC `MonoFam S n (Phi:('i->V)->'i->V)` THEN
   REWRITE_TAC[MapsFam; MonoFam] THEN ASM_SIMP_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LFPFAMSET_EQ\n%!";;
let LFPFAMSET_EQ = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0 i.
     SetTheory S /\ IsClosedFam S n Phi L0 /\ MonoFam S n Phi /\ MapsFam S n Phi
     ==> Phi (lfpFamSet S n Phi L0) i = lfpFamSet S n Phi L0 i`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_SUB_ANTISYMM THEN
  EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`] LFPFAMSET_CLOSED) THEN
  MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`] LFPFAMSET_FIXED) THEN
  ASM_REWRITE_TAC[FamLe] THEN SIMP_TAC[]);;

let sepFam = new_definition
  `sepFam S n (Phi : ('i -> V) -> 'i -> V) L0 (P : 'i -> V -> bool) (i : 'i) =
     st_sep S (lfpFamSet S n Phi L0 i) (P i)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SEPFAM_MEM\n%!";;
let SEPFAM_MEM = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0 P.
     SetTheory S /\ IsClosedFam S n Phi L0
     ==> InUniv S n (sepFam S n Phi L0 P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`] LFPFAMSET_MEM) THEN
  ASM_REWRITE_TAC[InUniv; sepFam] THEN ASM_SIMP_TAC[ST_SEP_MEM_TG]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SEPFAM_LE\n%!";;
let SEPFAM_LE = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0 P.
     SetTheory S ==> FamLe S (sepFam S n Phi L0 P) (lfpFamSet S n Phi L0)`,
  REWRITE_TAC[FamLe; st_Sub; sepFam] THEN SIMP_TAC[ST_MEM_SEP]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LFPFAMSET_INDUCTION\n%!";;
let LFPFAMSET_INDUCTION = prove
 (`!S n (Phi : ('i -> V) -> 'i -> V) L0 P i x.
     SetTheory S /\ IsClosedFam S n Phi L0 /\ MonoFam S n Phi /\
     (!j y. st_mem S y (Phi (sepFam S n Phi L0 P) j) ==> P j y) /\
     st_mem S x (lfpFamSet S n Phi L0 i)
     ==> P i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IsClosedFam S n (Phi:('i->V)->'i->V) (sepFam S n Phi L0 P)` ASSUME_TAC THENL
  [REWRITE_TAC[IsClosedFam] THEN CONJ_TAC THENL
   [MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`; `P:'i->V->bool`] SEPFAM_MEM) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[FamLe; st_Sub; sepFam] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ST_MEM_SEP] THEN
    MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`; `P:'i->V->bool`] SEPFAM_MEM) THEN
    MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`] LFPFAMSET_MEM) THEN
    MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`; `P:'i->V->bool`] SEPFAM_LE) THEN
    MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`] LFPFAMSET_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `MonoFam S n (Phi:('i->V)->'i->V)` THEN
    REWRITE_TAC[MonoFam] THEN
    DISCH_THEN (MP_TAC o SPECL [`sepFam S n (Phi:('i->V)->'i->V) L0 P`;
                                `lfpFamSet S n (Phi:('i->V)->'i->V) L0`]) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `FamLe S (Phi (lfpFamSet S n (Phi:('i->V)->'i->V) L0)) (lfpFamSet S n Phi L0)` THEN
    REWRITE_TAC[FamLe; st_Sub] THEN ASM_SIMP_TAC[]];
   MP_TAC (ISPECL [`S:st_ops`; `n:num`; `Phi:('i->V)->'i->V`; `L0:'i->V`;
                   `sepFam S n (Phi:('i->V)->'i->V) L0 P`] LFPFAMSET_LEAST) THEN
   ASM_REWRITE_TAC[FamLe; st_Sub; sepFam] THEN ASM_SIMP_TAC[ST_MEM_SEP]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CLOSEDFAM_ZERO\n%!";;
let CLOSEDFAM_ZERO = prove
 (`!S (Phi : ('i -> V) -> 'i -> V).
     SetTheory S /\ MapsFam S 0 Phi
     ==> IsClosedFam S 0 Phi (\i. st_unitSet S)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `InUniv S 0 (\i:'i. st_unitSet S)` ASSUME_TAC THENL
  [REWRITE_TAC[InUniv; st_unitSet] THEN ASM_SIMP_TAC[ST_MEM_TG_ZERO; ST_MEM_UPAIR];
   REWRITE_TAC[IsClosedFam] THEN ASM_REWRITE_TAC[FamLe; st_Sub] THEN
   UNDISCH_TAC `MapsFam S 0 (Phi:('i->V)->'i->V)` THEN
   REWRITE_TAC[MapsFam] THEN DISCH_THEN (MP_TAC o SPEC `(\i:'i. st_unitSet S)`) THEN
   ASM_REWRITE_TAC[InUniv; st_unitSet] THEN
   ASM_SIMP_TAC[ST_MEM_TG_ZERO; ST_MEM_UPAIR]]);;

(* Section 2-4 test *)
let name_INDUCT, name_RECURSION = define_type
  "kname = NAnon
         | NStr kname (num list)
         | NNum kname num";;

let falseName   = new_definition `falseName = NStr NAnon [70; 97; 108; 115; 101]`;;
let emptyName   = new_definition `emptyName = NStr NAnon [69; 109; 112; 116; 121]`;;
let eqName      = new_definition `eqName = NStr NAnon [69; 113]`;;
let natName     = new_definition `natName = NStr NAnon [78; 97; 116]`;;
let falseRecName = new_definition `falseRecName = NStr falseName [114; 101; 99]`;;
let emptyRecName = new_definition `emptyRecName = NStr emptyName [114; 101; 99]`;;
let eqReflName = new_definition `eqReflName = NStr eqName [114; 101; 102; 108]`;;
let eqRecName = new_definition `eqRecName = NStr eqName [114; 101; 99]`;;
let natZeroName = new_definition `natZeroName = NStr natName [122; 101; 114; 111]`;;
let natSuccName = new_definition `natSuccName = NStr natName [115; 117; 99; 99]`;;
let natRecName = new_definition `natRecName = NStr natName [114; 101; 99]`;;
let natDivName  = new_definition `natDivName = NStr natName [100; 105; 118]`;;
let natModName  = new_definition `natModName = NStr natName [109; 111; 100]`;;
let quotName     = new_definition `quotName = NStr NAnon [81; 117; 111; 116]`;;
let quotMkName   = new_definition `quotMkName = NStr quotName [109; 107]`;;
let quotLiftName = new_definition `quotLiftName = NStr quotName [108; 105; 102; 116]`;;
let quotIndName  = new_definition `quotIndName = NStr quotName [105; 110; 100]`;;
let quotSoundName = new_definition `quotSoundName = NStr quotName [115; 111; 117; 110; 100]`;;
let charName    = new_definition `charName = NStr NAnon [67; 104; 97; 114]`;;
let charOfNatName = new_definition `charOfNatName = NStr charName [111; 102; 78; 97; 116]`;;
let listName    = new_definition `listName = NStr NAnon [76; 105; 115; 116]`;;
let listNilName = new_definition `listNilName = NStr listName [110; 105; 108]`;;
let listConsName = new_definition `listConsName = NStr listName [99; 111; 110; 115]`;;
let stringOfListName = new_definition `stringOfListName = NStr (NStr NAnon [83; 116; 114; 105; 110; 103]) [111; 102; 76; 105; 115; 116]`;;
let uParamName  = new_definition `uParamName = NStr NAnon [117]`;;
let vParamName  = new_definition `vParamName = NStr NAnon [118]`;;
let u1ParamName = new_definition `u1ParamName = NStr NAnon [117; 95; 49]`;;

let level_INDUCT, level_RECURSION = define_type
  "klevel = LZero
          | LSucc klevel
          | LMax klevel klevel
          | LIMax klevel klevel
          | LParam kname";;

let LEVEL_EVAL = new_recursive_definition level_RECURSION
  `(!phi:kname->num. Level_eval phi LZero = 0) /\
   (!phi l. Level_eval phi (LSucc l) = SUC (Level_eval phi l)) /\
   (!phi a b. Level_eval phi (LMax a b) = MAX (Level_eval phi a) (Level_eval phi b)) /\
   (!phi a b. Level_eval phi (LIMax a b) = imax_nat (Level_eval phi a) (Level_eval phi b)) /\
   (!phi n. Level_eval phi (LParam n) = phi n)`;;

let LEVEL_SUBST_HEAD = new_recursive_definition list_RECURSION
  `(!k:kname. !rest n. Level_subst_head ([] : klevel list) k rest n = LZero) /\
   (!v vs k rest n.
      Level_subst_head (CONS v vs) k rest n =
      if k = n then v else rest vs n)`;;

let LEVEL_SUBST_GO = new_recursive_definition list_RECURSION
  `(!vs:klevel list. !n:kname. Level_subst_go ([] : kname list) vs n = LZero) /\
   (!k ks vs n.
      Level_subst_go (CONS k ks) vs n =
      Level_subst_head vs k (Level_subst_go ks) n)`;;

let LEVEL_SUBST = new_recursive_definition level_RECURSION
  `(!ks vs. Level_subst ks vs LZero = LZero) /\
   (!ks vs l. Level_subst ks vs (LSucc l) = LSucc (Level_subst ks vs l)) /\
   (!ks vs a b. Level_subst ks vs (LMax a b) = LMax (Level_subst ks vs a) (Level_subst ks vs b)) /\
   (!ks vs a b. Level_subst ks vs (LIMax a b) = LIMax (Level_subst ks vs a) (Level_subst ks vs b)) /\
   (!ks vs n. Level_subst ks vs (LParam n) = Level_subst_go ks vs n)`;;

let LEVEL_SUBSTFN = new_definition
  `Level_substFn phi ks vs n = Level_eval phi (Level_subst_go ks vs n)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_EVAL_SUBST\n%!";;
let LEVEL_EVAL_SUBST = prove
 (`!phi ks vs u.
     Level_eval phi (Level_subst ks vs u) = Level_eval (Level_substFn phi ks vs) u`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC level_INDUCT THEN
  ASM_SIMP_TAC[LEVEL_EVAL; LEVEL_SUBST; LEVEL_SUBSTFN]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBST_GO_MAP\n%!";;
let LEVEL_SUBST_GO_MAP = prove
 (`!ks vs params ls n.
     Level_subst_go ks (MAP (Level_subst params ls) vs) n =
     Level_subst params ls (Level_subst_go ks vs n)`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[LEVEL_SUBST_GO; LEVEL_SUBST];
   LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD; LEVEL_SUBST];
    REPEAT GEN_TAC THEN REWRITE_TAC[MAP; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBSTFN_COMP\n%!";;
let LEVEL_SUBSTFN_COMP = prove
 (`!phi params ls ks vs n.
     Level_substFn phi ks (MAP (Level_subst params ls) vs) n =
     Level_substFn (Level_substFn phi params ls) ks vs n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO_MAP; LEVEL_EVAL_SUBST]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBSTFN_NIL\n%!";;
let LEVEL_SUBSTFN_NIL = prove
 (`!phi1 phi2 n. Level_substFn phi1 [] [] n = Level_substFn phi2 [] [] n`,
  REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_EVAL]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBSTFN_ZERO_ONE\n%!";;
let LEVEL_SUBSTFN_ZERO_ONE = prove
 (`!phi1 phi2 n.
     Level_substFn phi1 [uParamName] [LZero] n =
     Level_substFn phi2 [uParamName] [LZero] n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LEVEL_EVAL]);;

(* Every literal list universe is zero. The declaration may name its
   sole parameter freely; the reading does not depend on that name. *)
let LEVEL_SUBST_GO_NIL_VALUES = prove
 (`!ks n. Level_subst_go ks [] n = LZero`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LEVEL_SUBST_GO; LEVEL_SUBST_HEAD]);;
let LEVEL_SUBSTFN_ZERO_SINGLE = prove
 (`!ks phi. Level_substFn phi ks [LZero] = (\n:kname. 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ks:kname list` list_CASES) THEN
  REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD; LEVEL_SUBST_GO_NIL_VALUES] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[LEVEL_EVAL]);;

let LEVEL_COMBINING = new_definition
  `Level_combining u v =
     if u = LZero then v
     else if v = LZero then u
     else LMax u v`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_EVAL_COMBINING\n%!";;
let LEVEL_EVAL_COMBINING = prove
 (`!phi u v.
     Level_eval phi (Level_combining u v) =
     MAX (Level_eval phi u) (Level_eval phi v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEVEL_COMBINING] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[LEVEL_EVAL; MAX; LE_0; LE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let LEVEL_SIMPLIFY = new_recursive_definition level_RECURSION
  `(Level_simplify LZero = LZero) /\
   (!u. Level_simplify (LSucc u) = LSucc (Level_simplify u)) /\
   (!u v. Level_simplify (LMax u v) =
          Level_combining (Level_simplify u) (Level_simplify v)) /\
   (!u v. Level_simplify (LIMax u v) =
          if Level_simplify v = LZero then LZero
          else LIMax (Level_simplify u) (Level_simplify v)) /\
   (!n. Level_simplify (LParam n) = LParam n)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_EVAL_SIMPLIFY\n%!";;
let LEVEL_EVAL_SIMPLIFY = prove
 (`!phi u. Level_eval phi (Level_simplify u) = Level_eval phi u`,
  GEN_TAC THEN MATCH_MP_TAC level_INDUCT THEN
  REWRITE_TAC[LEVEL_SIMPLIFY; LEVEL_EVAL] THEN REPEAT CONJ_TAC THENL
  [SIMP_TAC[];
   SIMP_TAC[LEVEL_EVAL_COMBINING];
   REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
   ASM_REWRITE_TAC[LEVEL_EVAL; imax_nat] THEN
   FIRST_X_ASSUM (MP_TAC o AP_TERM `Level_eval phi`) THEN
   ASM_REWRITE_TAC[LEVEL_EVAL] THEN SIMP_TAC[]]);;

let LEVEL_ISEQUIV = new_definition
  `Level_isEquiv (u : klevel) (v : klevel) <=>
     (u = v \/ Level_simplify u = Level_simplify v)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_ISEQUIV_SOUND\n%!";;
let LEVEL_ISEQUIV_SOUND = prove
 (`!u v phi. Level_isEquiv u v ==> Level_eval phi u = Level_eval phi v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEVEL_ISEQUIV] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPECL [`phi:kname->num`; `u:klevel`] LEVEL_EVAL_SIMPLIFY) THEN
  MP_TAC (ISPECL [`phi:kname->num`; `v:klevel`] LEVEL_EVAL_SIMPLIFY) THEN
  ASM_SIMP_TAC[]);;

(* Exact always-zero test used by the complete record reconstruction.
   General semantic level comparison is a separate, option-valued algorithm. *)
let LEVEL_MAX_ZERO = prove
 (`!m n. MAX m n = 0 <=> m = 0 /\ n = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[LE_0; LE_ANTISYM]);;
let LEVEL_IMAX_ZERO = prove
 (`!m n. imax_nat m n = 0 <=> n = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[imax_nat] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[LEVEL_MAX_ZERO]);;
let LEVEL_COMBINING_ZERO = prove
 (`!u v. Level_combining u v = LZero <=> u = LZero /\ v = LZero`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEVEL_COMBINING] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "klevel"]);;
let LEVEL_SIMPLIFY_ZERO_IFF = prove
 (`!u. Level_simplify u = LZero <=> Level_eval (\n:kname. 1) u = 0`,
  MATCH_MP_TAC level_INDUCT THEN
  REWRITE_TAC[LEVEL_SIMPLIFY; LEVEL_EVAL; distinctness "klevel"; NOT_SUC; ARITH_EQ] THEN
  CONJ_TAC THENL
  [SIMP_TAC[LEVEL_COMBINING_ZERO; LEVEL_MAX_ZERO];
   REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
   ASM_REWRITE_TAC[distinctness "klevel"; LEVEL_IMAX_ZERO] THEN ASM_MESON_TAC[]]);;
let LEVEL_ZERO_TEST_EXACT = prove
 (`!u. Level_isEquiv u LZero <=> !phi. Level_eval phi u = 0`,
  GEN_TAC THEN EQ_TAC THENL
  [MESON_TAC[LEVEL_ISEQUIV_SOUND; LEVEL_EVAL];
   DISCH_TAC THEN REWRITE_TAC[LEVEL_ISEQUIV; LEVEL_SIMPLIFY] THEN DISJ2_TAC THEN
   REWRITE_TAC[LEVEL_SIMPLIFY_ZERO_IFF] THEN ASM_REWRITE_TAC[]]);;

let LEVEL_ISEQUIVLIST_HEAD = new_recursive_definition list_RECURSION
  `(!u:klevel. !r. Level_isEquivList_head ([] : klevel list) u r <=> F) /\
   (!v vs u r.
      Level_isEquivList_head (CONS v vs) u r <=>
      Level_isEquiv u v /\ r vs)`;;

let LEVEL_ISEQUIVLIST = new_recursive_definition list_RECURSION
  `(!vs:klevel list. Level_isEquivList ([] : klevel list) vs <=> (vs = [])) /\
   (!u us vs.
      Level_isEquivList (CONS u us) vs <=>
      Level_isEquivList_head vs u (Level_isEquivList us))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBST_GO_CONGR\n%!";;
let LEVEL_SUBST_GO_CONGR = prove
 (`!ks us vs phi n.
     Level_isEquivList us vs
     ==> Level_eval phi (Level_subst_go ks us n) =
         Level_eval phi (Level_subst_go ks vs n)`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[LEVEL_SUBST_GO];
   REPEAT GEN_TAC THEN
   DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `u1:klevel` (X_CHOOSE_THEN `us1:klevel list` SUBST1_TAC))
     (ISPEC `us:klevel list` list_CASES) THEN
   DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `v1:klevel` (X_CHOOSE_THEN `vs1:klevel list` SUBST1_TAC))
     (ISPEC `vs:klevel list` list_CASES) THEN
   REWRITE_TAC[LEVEL_ISEQUIVLIST; LEVEL_ISEQUIVLIST_HEAD;
               NOT_CONS_NIL; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD] THEN
   STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC LEVEL_ISEQUIV_SOUND THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBSTFN_CONGR\n%!";;
let LEVEL_SUBSTFN_CONGR = prove
 (`!ks us vs phi n.
     Level_isEquivList us vs
     ==> Level_substFn phi ks us n = Level_substFn phi ks vs n`,
  REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO_CONGR]);;

(* Literals and Kernel Expressions *)
let literal_INDUCT, literal_RECURSION = define_type
  "kliteral = LitNat num
            | LitStr (num list)";;

let expr_INDUCT, expr_RECURSION = define_type
  "kexpr = EBVar num
         | EFVar num kexpr
         | ESort klevel
         | EConst kname (klevel list)
         | EApp kexpr kexpr
         | ELam kexpr kexpr
         | EForall kexpr kexpr
         | ELet kexpr kexpr kexpr
         | ELit kliteral
         | EProj kname num kexpr";;

let natLitToConstructor = new_recursive_definition num_RECURSION
  `(natLitToConstructor 0 = EConst natZeroName []) /\
   (!k. natLitToConstructor (SUC k) = EApp (EConst natSuccName []) (ELit (LitNat k)))`;;

let charListToConstructor = new_recursive_definition list_RECURSION
  `(charListToConstructor ([] : num list) =
      EApp (EConst listNilName [LZero]) (EConst charName [])) /\
   (!c cs. charListToConstructor (CONS c cs) =
      EApp
        (EApp
          (EApp (EConst listConsName [LZero]) (EConst charName []))
          (EApp (EConst charOfNatName []) (ELit (LitNat c))))
        (charListToConstructor cs))`;;

let strLitToConstructor = new_definition
  `strLitToConstructor cs = EApp (EConst stringOfListName []) (charListToConstructor cs)`;;

(* De Bruijn operations: liftN, inst, inst0, instL *)
let liftN = new_recursive_definition expr_RECURSION
  `(!n k i. liftN n k (EBVar i) = if i < k then EBVar i else EBVar (i + n)) /\
   (!n k idx ty. liftN n k (EFVar idx ty) = EFVar idx (liftN n k ty)) /\
   (!n k u. liftN n k (ESort u) = ESort u) /\
   (!n k c ls. liftN n k (EConst c ls) = EConst c ls) /\
   (!n k f a. liftN n k (EApp f a) = EApp (liftN n k f) (liftN n k a)) /\
   (!n k ty b. liftN n k (ELam ty b) = ELam (liftN n k ty) (liftN n (SUC k) b)) /\
   (!n k ty b. liftN n k (EForall ty b) = EForall (liftN n k ty) (liftN n (SUC k) b)) /\
   (!n k ty v b. liftN n k (ELet ty v b) = ELet (liftN n k ty) (liftN n k v) (liftN n (SUC k) b)) /\
   (!n k l. liftN n k (ELit l) = ELit l) /\
   (!n k s i sub. liftN n k (EProj s i sub) = EProj s i (liftN n k sub))`;;

let inst = new_recursive_definition expr_RECURSION
  `(!i a k. inst (EBVar i) a k =
      if i < k then EBVar i
      else if i = k then liftN k 0 a
      else EBVar (i - 1)) /\
   (!idx ty a k. inst (EFVar idx ty) a k = EFVar idx (inst ty a k)) /\
   (!u a k. inst (ESort u) a k = ESort u) /\
   (!c ls a k. inst (EConst c ls) a k = EConst c ls) /\
   (!f b a k. inst (EApp f b) a k = EApp (inst f a k) (inst b a k)) /\
   (!ty b a k. inst (ELam ty b) a k = ELam (inst ty a k) (inst b a (SUC k))) /\
   (!ty b a k. inst (EForall ty b) a k = EForall (inst ty a k) (inst b a (SUC k))) /\
   (!ty v b a k. inst (ELet ty v b) a k = ELet (inst ty a k) (inst v a k) (inst b a (SUC k))) /\
   (!l a k. inst (ELit l) a k = ELit l) /\
   (!s i sub a k. inst (EProj s i sub) a k = EProj s i (inst sub a k))`;;

let inst0 = new_definition `inst0 e a = inst e a 0`;;

let instL = new_recursive_definition expr_RECURSION
  `(!ks us i. instL ks us (EBVar i) = EBVar i) /\
   (!ks us idx ty. instL ks us (EFVar idx ty) = EFVar idx (instL ks us ty)) /\
   (!ks us u. instL ks us (ESort u) = ESort (Level_subst ks us u)) /\
   (!ks us c vs. instL ks us (EConst c vs) = EConst c (MAP (Level_subst ks us) vs)) /\
   (!ks us f a. instL ks us (EApp f a) = EApp (instL ks us f) (instL ks us a)) /\
   (!ks us ty b. instL ks us (ELam ty b) = ELam (instL ks us ty) (instL ks us b)) /\
   (!ks us ty b. instL ks us (EForall ty b) = EForall (instL ks us ty) (instL ks us b)) /\
   (!ks us ty v b. instL ks us (ELet ty v b) = ELet (instL ks us ty) (instL ks us v) (instL ks us b)) /\
   (!ks us l. instL ks us (ELit l) = ELit l) /\
   (!ks us s i sub. instL ks us (EProj s i sub) = EProj s i (instL ks us sub))`;;

let usesVar = new_recursive_definition expr_RECURSION
  `(!k i. usesVar k (EBVar i) <=> (i = k)) /\
   (!k idx ty. usesVar k (EFVar idx ty) <=> usesVar k ty) /\
   (!k u. usesVar k (ESort u) <=> F) /\
   (!k c us. usesVar k (EConst c us) <=> F) /\
   (!k f a. usesVar k (EApp f a) <=> usesVar k f \/ usesVar k a) /\
   (!k ty b. usesVar k (ELam ty b) <=> usesVar k ty \/ usesVar (SUC k) b) /\
   (!k ty b. usesVar k (EForall ty b) <=> usesVar k ty \/ usesVar (SUC k) b) /\
   (!k ty v b. usesVar k (ELet ty v b) <=> usesVar k ty \/ usesVar k v \/ usesVar (SUC k) b) /\
   (!k l. usesVar k (ELit l) <=> F) /\
   (!k s i sub. usesVar k (EProj s i sub) <=> usesVar k sub)`;;

let looseBVarsBounded = new_recursive_definition expr_RECURSION
  `(!k i. looseBVarsBounded k (EBVar i) <=> i < k) /\
   (!k idx ty. looseBVarsBounded k (EFVar idx ty) <=> looseBVarsBounded k ty) /\
   (!k u. looseBVarsBounded k (ESort u) <=> T) /\
   (!k c us. looseBVarsBounded k (EConst c us) <=> T) /\
   (!k f a. looseBVarsBounded k (EApp f a) <=> looseBVarsBounded k f /\ looseBVarsBounded k a) /\
   (!k ty b. looseBVarsBounded k (ELam ty b) <=> looseBVarsBounded k ty /\ looseBVarsBounded (SUC k) b) /\
   (!k ty b. looseBVarsBounded k (EForall ty b) <=> looseBVarsBounded k ty /\ looseBVarsBounded (SUC k) b) /\
   (!k ty v b. looseBVarsBounded k (ELet ty v b) <=>
      looseBVarsBounded k ty /\ looseBVarsBounded k v /\ looseBVarsBounded (SUC k) b) /\
   (!k l. looseBVarsBounded k (ELit l) <=> T) /\
   (!k s i sub. looseBVarsBounded k (EProj s i sub) <=> looseBVarsBounded k sub)`;;

(* Global Environment, ConstantInfo, Declarations *)
let check_mode_INDUCT, check_mode_RECURSION = define_type
  "check_mode = ModeVerified
              | ModeTrusted
              | ModeVerifiedEager
              | ModeTrustedEager";;

let verifiedChecks = new_recursive_definition check_mode_RECURSION
  `(verifiedChecks ModeVerified <=> T) /\
   (verifiedChecks ModeVerifiedEager <=> T) /\
   (verifiedChecks ModeTrusted <=> F) /\
   (verifiedChecks ModeTrustedEager <=> F)`;;

let constant_val_INDUCT, constant_val_RECURSION = define_type
  "constant_val = MK_constant_val kname (kname list) kexpr";;

let cv_name = new_recursive_definition constant_val_RECURSION
  `!n lps ty. cv_name (MK_constant_val n lps ty) = n`;;
let cv_lparams = new_recursive_definition constant_val_RECURSION
  `!n lps ty. cv_lparams (MK_constant_val n lps ty) = lps`;;
let cv_type = new_recursive_definition constant_val_RECURSION
  `!n lps ty. cv_type (MK_constant_val n lps ty) = ty`;;

let hint_INDUCT, hint_RECURSION = define_type
  "reducibility_hint = HintOpaque | HintAbbrev | HintRegular num";;

let basis_kind_INDUCT, basis_kind_RECURSION = define_type
  "basis_kind = BasisEq | BasisNat | BasisEmpty | BasisFalse | BasisQuot";;

let quot_kind_INDUCT, quot_kind_RECURSION = define_type
  "quot_kind = QType | QCtor | QLift | QInd | QSound";;

let rec_fire_INDUCT, rec_fire_RECURSION = define_type
  "rec_fire = FirePlain | FireNested (klevel list) (kexpr list)";;
let rec_rule_INDUCT, rec_rule_RECURSION = define_type
  "rec_rule = MK_rec_ruleAll kname num num rec_fire kexpr bool bool";;
let MK_rec_rule = new_definition
  `MK_rec_rule c nf rhs = MK_rec_ruleAll c nf 0 FirePlain rhs F F`;;
let rr_ctor = new_recursive_definition rec_rule_RECURSION
  `!c nf np fire rhs k eta. rr_ctor (MK_rec_ruleAll c nf np fire rhs k eta) = c`;;
let rr_ctor = CONJ rr_ctor (prove (`!c nf rhs. rr_ctor (MK_rec_rule c nf rhs) = c`, REWRITE_TAC[MK_rec_rule; rr_ctor]));;
let rr_nfields = new_recursive_definition rec_rule_RECURSION
  `!c nf np fire rhs k eta. rr_nfields (MK_rec_ruleAll c nf np fire rhs k eta) = nf`;;
let rr_nfields = CONJ rr_nfields (prove (`!c nf rhs. rr_nfields (MK_rec_rule c nf rhs) = nf`, REWRITE_TAC[MK_rec_rule; rr_nfields]));;
let rr_ctorParams = new_recursive_definition rec_rule_RECURSION
  `!c nf np fire rhs k eta. rr_ctorParams (MK_rec_ruleAll c nf np fire rhs k eta) = np`;;
let rr_ctorParams = CONJ rr_ctorParams (prove (`!c nf rhs. rr_ctorParams (MK_rec_rule c nf rhs) = 0`, REWRITE_TAC[MK_rec_rule; rr_ctorParams]));;
let rr_fire = new_recursive_definition rec_rule_RECURSION
  `!c nf np fire rhs k eta. rr_fire (MK_rec_ruleAll c nf np fire rhs k eta) = fire`;;
let rr_fire = CONJ rr_fire (prove (`!c nf rhs. rr_fire (MK_rec_rule c nf rhs) = FirePlain`, REWRITE_TAC[MK_rec_rule; rr_fire]));;
let rr_rhs = new_recursive_definition rec_rule_RECURSION
  `!c nf np fire rhs k eta. rr_rhs (MK_rec_ruleAll c nf np fire rhs k eta) = rhs`;;
let rr_rhs = CONJ rr_rhs (prove (`!c nf rhs. rr_rhs (MK_rec_rule c nf rhs) = rhs`, REWRITE_TAC[MK_rec_rule; rr_rhs]));;
let rr_k = new_recursive_definition rec_rule_RECURSION
  `!c nf np fire rhs k eta. rr_k (MK_rec_ruleAll c nf np fire rhs k eta) = k`;;
let rr_k = CONJ rr_k (prove (`!c nf rhs. rr_k (MK_rec_rule c nf rhs) = F`, REWRITE_TAC[MK_rec_rule; rr_k]));;
let rr_eta = new_recursive_definition rec_rule_RECURSION
  `!c nf np fire rhs k eta. rr_eta (MK_rec_ruleAll c nf np fire rhs k eta) = eta`;;
let rr_eta = CONJ rr_eta (prove (`!c nf rhs. rr_eta (MK_rec_rule c nf rhs) = F`, REWRITE_TAC[MK_rec_rule; rr_eta]));;

(* Complete inductive capability metadata from the pinned kernel. *)
let ind_caps_INDUCT, ind_caps_RECURSION = define_type
  "ind_caps = MK_ind_caps bool kname num num bool num bool ((kname list) option) (kname list) num (kname list)";;
let defaultIndCaps = new_definition
  `defaultIndCaps = MK_ind_caps F NAnon 0 0 F 0 F (SOME []) [] 0 []`;;
let caps_eta = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_eta (MK_ind_caps eta ec ep ef un up rk sz all np cs) = eta`;;
let caps_etaCtor = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_etaCtor (MK_ind_caps eta ec ep ef un up rk sz all np cs) = ec`;;
let caps_etaParams = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_etaParams (MK_ind_caps eta ec ep ef un up rk sz all np cs) = ep`;;
let caps_etaFields = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_etaFields (MK_ind_caps eta ec ep ef un up rk sz all np cs) = ef`;;
let caps_unitlike = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_unitlike (MK_ind_caps eta ec ep ef un up rk sz all np cs) = un`;;
let caps_unitParams = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_unitParams (MK_ind_caps eta ec ep ef un up rk sz all np cs) = up`;;
let caps_ruleK = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_ruleK (MK_ind_caps eta ec ep ef un up rk sz all np cs) = rk`;;
let caps_sortZ = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_sortZ (MK_ind_caps eta ec ep ef un up rk sz all np cs) = sz`;;
let caps_all = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_all (MK_ind_caps eta ec ep ef un up rk sz all np cs) = all`;;
let caps_nparams = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_nparams (MK_ind_caps eta ec ep ef un up rk sz all np cs) = np`;;
let caps_ctors = new_recursive_definition ind_caps_RECURSION
  `!eta ec ep ef un up rk sz all np cs. caps_ctors (MK_ind_caps eta ec ep ef un up rk sz all np cs) = cs`;;
let constant_info_INDUCT, constant_info_RECURSION = define_type
  "constant_info = CIAxiom constant_val
                 | CIDefn constant_val kexpr reducibility_hint
                 | CIThm constant_val
                 | CIIndAll constant_val ind_caps
                 | CICtor constant_val num num
                 | CIRec constant_val num num (rec_rule list)";;

let CIInd = new_definition `CIInd cv = CIIndAll cv defaultIndCaps`;;
let ci_indCaps = new_recursive_definition constant_info_RECURSION
  `(!cv. ci_indCaps (CIAxiom cv) = NONE) /\
   (!cv v h. ci_indCaps (CIDefn cv v h) = NONE) /\
   (!cv. ci_indCaps (CIThm cv) = NONE) /\
   (!cv caps. ci_indCaps (CIIndAll cv caps) = SOME caps) /\
   (!cv np nf. ci_indCaps (CICtor cv np nf) = NONE) /\
   (!cv mj rp rls. ci_indCaps (CIRec cv mj rp rls) = NONE)`;;


let toConstantVal = new_recursive_definition constant_info_RECURSION
  `(!cv. toConstantVal (CIAxiom cv) = cv) /\
   (!cv v h. toConstantVal (CIDefn cv v h) = cv) /\
   (!cv. toConstantVal (CIThm cv) = cv) /\
   (!cv caps. toConstantVal (CIIndAll cv caps) = cv) /\
   (!cv np nf. toConstantVal (CICtor cv np nf) = cv) /\
   (!cv mj rp rls. toConstantVal (CIRec cv mj rp rls) = cv)`;;
let toConstantVal = CONJ toConstantVal (prove (`!cv. toConstantVal (CIInd cv) = cv`, REWRITE_TAC[CIInd; toConstantVal]));;

let ci_name = new_definition `ci_name ci = cv_name (toConstantVal ci)`;;

let rec_rules_value = new_recursive_definition list_RECURSION
  `(rec_rules_value ([] : rec_rule list) = (NONE : kexpr option)) /\
   (!rl rls. rec_rules_value (CONS rl rls) = SOME (rr_rhs rl))`;;

let const_value = new_recursive_definition constant_info_RECURSION
  `(!cv v h. const_value (CIDefn cv v h) = SOME v) /\
   (!cv. const_value (CIAxiom cv) = NONE) /\
   (!cv. const_value (CIThm cv) = NONE) /\
   (!cv caps. const_value (CIIndAll cv caps) = NONE) /\
   (!cv np nf. const_value (CICtor cv np nf) = NONE) /\
   (!cv mj rp rls. const_value (CIRec cv mj rp rls) = NONE)`;;
let const_value = CONJ const_value (prove (`!cv. const_value (CIInd cv) = NONE`, REWRITE_TAC[CIInd; const_value]));;

let declaration_INDUCT, declaration_RECURSION = define_type
  "kdeclaration = DeclAxiom constant_val
                | DeclDefn constant_val kexpr reducibility_hint
                | DeclThm constant_val kexpr
                | DeclOpaque constant_val kexpr
                | DeclBasis basis_kind
                | DeclInd (constant_info list) num
                | DeclQuot quot_kind constant_val";;

let proj_entry_INDUCT, proj_entry_RECURSION = define_type
  "proj_entry = MK_proj_entry kname num (kname list) num kname num kexpr klevel klevel";;

let pe_struct = new_recursive_definition proj_entry_RECURSION
  `!s idx lps np ctor nf body fs ss.
     pe_struct (MK_proj_entry s idx lps np ctor nf body fs ss) = s`;;

let pe_idx = new_recursive_definition proj_entry_RECURSION
  `!s idx lps np ctor nf body fs ss.
     pe_idx (MK_proj_entry s idx lps np ctor nf body fs ss) = idx`;;

let kenv_INDUCT, kenv_RECURSION = define_type
  "kenv = MK_env (constant_info list) (proj_entry list)";;

let env_consts = new_recursive_definition kenv_RECURSION
  `!cs ts. env_consts (MK_env cs ts) = cs`;;
let env_tables = new_recursive_definition kenv_RECURSION
  `!cs ts. env_tables (MK_env cs ts) = ts`;;
let ENV_EMPTY = new_definition `Env_empty = MK_env [] []`;;

let find_const = new_recursive_definition list_RECURSION
  `(!n:kname. find_const ([] : constant_info list) n = NONE) /\
   (!c cs n. find_const (CONS c cs) n =
      if ci_name c = n then SOME c else find_const cs n)`;;

let ENV_FIND = new_definition
  `Env_find env n = find_const (env_consts env) n`;;

let find_proj = new_recursive_definition list_RECURSION
  `(!tn:kname. !i:num. find_proj ([] : proj_entry list) tn i = NONE) /\
   (!e rest tn i. find_proj (CONS e rest) tn i =
      if pe_struct e = tn /\ pe_idx e = i then SOME e
      else find_proj rest tn i)`;;

let ENV_FINDPROJ = new_definition
  `Env_findProj env tn i = find_proj (env_tables env) tn i`;;

let pin_set_INDUCT, pin_set_RECURSION = define_type
  "nat_op_pin_set = MK_pin_set num kexpr kexpr";;

let pin_div = new_recursive_definition pin_set_RECURSION
  `!n d m. pin_div (MK_pin_set n d m) = d`;;
let pin_mod = new_recursive_definition pin_set_RECURSION
  `!n d m. pin_mod (MK_pin_set n d m) = m`;;

(* Spine decomposition and sort-ending telescope helpers *)
let mkAppN = new_recursive_definition list_RECURSION
  `(!f:kexpr. mkAppN f ([] : kexpr list) = f) /\
   (!f a rest. mkAppN f (CONS a rest) = mkAppN (EApp f a) rest)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MKAPPN_APPEND\n%!";;
let MKAPPN_APPEND = prove
 (`!l1 l2 f. mkAppN f (APPEND l1 l2) = mkAppN (mkAppN f l1) l2`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; mkAppN]);;

let getAppFn = new_recursive_definition expr_RECURSION
  `(!i. getAppFn (EBVar i) = EBVar i) /\
   (!idx ty. getAppFn (EFVar idx ty) = EFVar idx ty) /\
   (!u. getAppFn (ESort u) = ESort u) /\
   (!c us. getAppFn (EConst c us) = EConst c us) /\
   (!f a. getAppFn (EApp f a) = getAppFn f) /\
   (!ty b. getAppFn (ELam ty b) = ELam ty b) /\
   (!ty b. getAppFn (EForall ty b) = EForall ty b) /\
   (!ty v b. getAppFn (ELet ty v b) = ELet ty v b) /\
   (!l. getAppFn (ELit l) = ELit l) /\
   (!s i sub. getAppFn (EProj s i sub) = EProj s i sub)`;;

let getAppArgs = new_recursive_definition expr_RECURSION
  `(!i. getAppArgs (EBVar i) = ([] : kexpr list)) /\
   (!idx ty. getAppArgs (EFVar idx ty) = ([] : kexpr list)) /\
   (!u. getAppArgs (ESort u) = ([] : kexpr list)) /\
   (!c us. getAppArgs (EConst c us) = ([] : kexpr list)) /\
   (!f a. getAppArgs (EApp f a) = APPEND (getAppArgs f) [a]) /\
   (!ty b. getAppArgs (ELam ty b) = ([] : kexpr list)) /\
   (!ty b. getAppArgs (EForall ty b) = ([] : kexpr list)) /\
   (!ty v b. getAppArgs (ELet ty v b) = ([] : kexpr list)) /\
   (!l. getAppArgs (ELit l) = ([] : kexpr list)) /\
   (!s i sub. getAppArgs (EProj s i sub) = ([] : kexpr list))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MKAPPN_GETAPP\n%!";;
let MKAPPN_GETAPP = prove
 (`!e. mkAppN (getAppFn e) (getAppArgs e) = e`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[getAppFn; getAppArgs; mkAppN; MKAPPN_APPEND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[mkAppN]);;

let isSortTele = new_recursive_definition expr_RECURSION
  `(!i. isSortTele (EBVar i) <=> F) /\
   (!idx ty. isSortTele (EFVar idx ty) <=> F) /\
   (!u. isSortTele (ESort u) <=> T) /\
   (!c us. isSortTele (EConst c us) <=> F) /\
   (!f a. isSortTele (EApp f a) <=> F) /\
   (!ty b. isSortTele (ELam ty b) <=> F) /\
   (!A B. isSortTele (EForall A B) <=> isSortTele B) /\
   (!ty v b. isSortTele (ELet ty v b) <=> F) /\
   (!l. isSortTele (ELit l) <=> F) /\
   (!s i sub. isSortTele (EProj s i sub) <=> F)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ISSORTTELE_INSTL\n%!";;
let ISSORTTELE_INSTL = prove
 (`!e ks ls. isSortTele e ==> isSortTele (instL ks ls e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[isSortTele; instL] THEN
  SIMP_TAC[]);;

(* Section 3 & 4: Denotes, Model, interp, WellDenoted, Sat, EnvModel, and Extension Lemmas *)

let vpush = new_recursive_definition num_RECURSION
  `(!x:V. !rho:num->V. vpush x rho 0 = x) /\
   (!x:V. !rho:num->V. !i. vpush x rho (SUC i) = rho i)`;;

let shiftE = new_definition
  `shiftE n k (rho : num -> V) i =
     if i < k then rho i else rho (i + n)`;;

let instE = new_definition
  `instE (v:V) k (rho : num -> V) i =
     if i < k then rho i else if i = k then v else rho (i - 1)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SHIFTE_ZERO\n%!";;
let SHIFTE_ZERO = prove
 (`!rho:num->V. !i. shiftE 0 0 rho i = rho i`,
  REWRITE_TAC[shiftE; LT; ADD_CLAUSES]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SHIFTE_ZERO_PUSH\n%!";;
let SHIFTE_ZERO_PUSH = prove
 (`!x:V. !rho:num->V. !i. shiftE 1 0 (vpush x rho) i = rho i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[shiftE; LT; GSYM ADD1; vpush]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SHIFTE_SUCC_PUSH\n%!";;
let SHIFTE_SUCC_PUSH = prove
 (`!n:num. !x:V. !rho:num->V. !i.
     shiftE (SUC n) 0 (vpush x rho) i = shiftE n 0 rho i`,
  REWRITE_TAC[shiftE; LT; ADD_CLAUSES; vpush]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] VPUSH_SHIFTE\n%!";;
let VPUSH_SHIFTE = prove
 (`!x:V. !n k. !rho:num->V. !i.
     vpush x (shiftE n k rho) i = shiftE n (SUC k) (vpush x rho) i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[vpush; shiftE; LT_0; LT_SUC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[vpush; ADD_CLAUSES]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] VPUSH_INSTE\n%!";;
let VPUSH_INSTE = prove
 (`!x:V. !a:V. !k. !rho:num->V. !i.
     vpush x (instE a k rho) i = instE a (SUC k) (vpush x rho) i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[vpush; instE; LT_0; NOT_SUC; LT_SUC; SUC_INJ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC (`i:num`, `j:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[SUC_SUB1; vpush] THEN
  SPEC_TAC (`k:num`, `m:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[LT_0]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTE_ZERO\n%!";;
let INSTE_ZERO = prove
 (`!a:V. !rho:num->V. !i. instE a 0 rho i = vpush a rho i`,
  GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[instE; vpush; LT; NOT_SUC; SUC_SUB1]);;

(* Inductive Denotes relation *)
let DENOTES_RULES, DENOTES_INDUCT, DENOTES_CASES = new_inductive_definition
  `(!S cval env phi rho i.
      Denotes S cval env phi rho (EBVar i) (rho i)) /\
   (!S cval env phi rho u.
      Denotes S cval env phi rho (ESort u) (st_typeU S (Level_eval phi u))) /\
   (!S cval env phi rho c ls ci.
      Env_find env c = SOME ci /\
      LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
      ==> Denotes S cval env phi rho (EConst c ls)
            (cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls))) /\
   (!S cval env phi rho f a vf va.
      Denotes S cval env phi rho f vf /\
      Denotes S cval env phi rho a va
      ==> Denotes S cval env phi rho (EApp f a) (st_app S vf va)) /\
   (!S cval env phi rho A b dA fb.
      Denotes S cval env phi rho A dA /\
      (!x. st_mem S x dA ==> Denotes S cval env phi (vpush x rho) b (fb x))
      ==> Denotes S cval env phi rho (ELam A b) (st_lamV S dA fb)) /\
   (!S cval env phi rho A B dA fB.
      Denotes S cval env phi rho A dA /\
      (!x. st_mem S x dA ==> Denotes S cval env phi (vpush x rho) B (fB x))
      ==> Denotes S cval env phi rho (EForall A B) (st_piV S dA fB)) /\
   (!S cval env phi rho ty v b dv db.
      Denotes S cval env phi rho v dv /\
      Denotes S cval env phi (vpush dv rho) b db
      ==> Denotes S cval env phi rho (ELet ty v b) db) /\
   (!S cval env phi rho n v.
      Denotes S cval env phi rho (natLitToConstructor n) v
      ==> Denotes S cval env phi rho (ELit (LitNat n)) v) /\
   (!S cval env phi rho s v.
      Denotes S cval env phi rho (strLitToConstructor s) v
      ==> Denotes S cval env phi rho (ELit (LitStr s)) v) /\
   (!S cval env phi rho tn i sub entry v.
      Env_findProj env tn i = SOME entry /\
      Denotes S cval env phi rho sub v
      ==> Denotes S cval env phi rho (EProj tn i sub) (st_field S (SUC i) v))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_BVAR_INV\n%!";;
let DENOTES_BVAR_INV = prove
 (`!S cval env phi rho i v.
     Denotes S cval env phi rho (EBVar i) v <=> (v = rho i)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [DENOTES_CASES] THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_SORT_INV\n%!";;
let DENOTES_SORT_INV = prove
 (`!S cval env phi rho u v.
     Denotes S cval env phi rho (ESort u) v <=> (v = st_typeU S (Level_eval phi u))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [DENOTES_CASES] THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_CONST_INV\n%!";;
let DENOTES_CONST_INV = prove
 (`!S cval env phi rho c ls v.
     Denotes S cval env phi rho (EConst c ls) v <=>
     (?ci. Env_find env c = SOME ci /\
           LENGTH ls = LENGTH (cv_lparams (toConstantVal ci)) /\
           v = cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [DENOTES_CASES] THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_APP_INV\n%!";;
let DENOTES_APP_INV = prove
 (`!S cval env phi rho f a v.
     Denotes S cval env phi rho (EApp f a) v <=>
     (?vf va. Denotes S cval env phi rho f vf /\
              Denotes S cval env phi rho a va /\
              v = st_app S vf va)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [DENOTES_CASES] THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;

(* Congruence of st_lamV and st_piV on domain elements *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ST_GRAPH_CONGR\n%!";;
let ST_GRAPH_CONGR = prove
 (`!S A f g. (!x. st_mem S x A ==> f x = g x)
             ==> st_graph S A f = st_graph S A g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_graph] THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ST_LAMV_CONGR\n%!";;
let ST_LAMV_CONGR = prove
 (`!S dA fb1 fb2.
     (!x. st_mem S x dA ==> fb1 x = fb2 x)
     ==> st_lamV S dA fb1 = st_lamV S dA fb2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_lamV; st_lamR] THEN
  SUBGOAL_THEN
    `((!x. st_mem S x dA ==> fb1 x = st_pt S) <=>
      (!x. st_mem S x dA ==> fb2 x = st_pt S))`
    SUBST1_TAC THENL
  [ASM_MESON_TAC[];
   AP_TERM_TAC THEN MATCH_MP_TAC ST_GRAPH_CONGR THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ST_PISET_CONGR\n%!";;
let ST_PISET_CONGR = prove
 (`!S dA fB1 fB2.
     (!x. st_mem S x dA ==> fB1 x = fB2 x)
     ==> st_piSet S dA fB1 = st_piSet S dA fB2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:V->V. (!x. st_mem S x dA ==> st_mem S (f x) (fB1 x)) <=>
              (!x. st_mem S x dA ==> st_mem S (f x) (fB2 x))`
   ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ASM_REWRITE_TAC[st_piSet]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ST_PIV_CONGR\n%!";;
let ST_PIV_CONGR = prove
 (`!S dA fB1 fB2.
     (!x. st_mem S x dA ==> fB1 x = fB2 x)
     ==> st_piV S dA fB1 = st_piV S dA fB2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_piV; st_piR] THEN
  SUBGOAL_THEN
    `((!x. st_mem S x dA ==> st_mem S (fB1 x) (st_univ S 0)) <=>
      (!x. st_mem S x dA ==> st_mem S (fB2 x) (st_univ S 0)))`
    SUBST1_TAC THENL
  [ASM_MESON_TAC[];
   SUBGOAL_THEN
     `((!x. st_mem S x dA ==> st_mem S (st_pt S) (fB1 x)) <=>
       (!x. st_mem S x dA ==> st_mem S (st_pt S) (fB2 x)))`
     SUBST1_TAC THENL
   [ASM_MESON_TAC[];
    AP_TERM_TAC THEN MATCH_MP_TAC ST_PISET_CONGR THEN ASM_REWRITE_TAC[]]]);;

(* Functionality (determinism) of Denotes *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_FUNCTIONAL\n%!";;
let DENOTES_FUNCTIONAL = prove
 (`!S cval env phi rho e v1.
     Denotes S cval env phi rho e v1
     ==> !v2. Denotes S cval env phi rho e v2 ==> v1 = v2`,
  MATCH_MP_TAC DENOTES_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  POP_ASSUM (MP_TAC o ONCE_REWRITE_RULE[DENOTES_CASES]) THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr";
              distinctness "kliteral"; injectivity "kliteral"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
  [ASM_MESON_TAC[option_INJ];
   ASM_MESON_TAC[];
   SUBGOAL_THEN `dA:V = dA'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];
    MATCH_MP_TAC ST_LAMV_CONGR THEN ASM_MESON_TAC[]];
   SUBGOAL_THEN `dA:V = dA'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];
    MATCH_MP_TAC ST_PIV_CONGR THEN ASM_MESON_TAC[]];
   ASM_MESON_TAC[];
   ASM_MESON_TAC[];
   ASM_MESON_TAC[];
   ASM_MESON_TAC[]]);;

(* The Model predicate on (S, env, cval) *)
let MODEL_PRED = new_definition
  `Model_pred S (env : kenv) (cval : kname -> (kname -> num) -> V) <=>
     (!c. MEM c (env_consts env)
          ==> !phi rho. ?vT. Denotes S cval env phi rho (cv_type (toConstantVal c)) vT /\
                             st_mem S (cval (ci_name c) phi) vT) /\
     (!phi rho vF. Denotes S cval env phi rho (EConst falseName []) vF
                   ==> vF = st_empty S) /\
     (!u phi rho A a b E.
        st_mem S A (st_typeU S (Level_eval phi u)) /\
        st_mem S a A /\
        st_mem S b A /\
        Denotes S cval env phi (vpush b (vpush a (vpush A rho)))
          (EApp (EApp (EApp (EConst eqName [u]) (EBVar 2)) (EBVar 1)) (EBVar 0)) E
        ==> E = st_eqv S a b)`;;

let MODEL_DEF = new_definition
  `Model S (env : kenv) <=> ?cval. Model_pred S env cval`;;

(* ------------------------------------------------------------------------- *)
(* 4. Recursive Evaluator (`interp`), `WellDenoted`, `Sat`, and `EnvModel`   *)
(*    Ported from ConLeche/Model/Interp.lean & Denotes.lean                  *)
(* ------------------------------------------------------------------------- *)

let interp_natLit = new_recursive_definition num_RECURSION
  `(!S cval phi. interp_natLit S (cval : kname -> (kname -> num) -> V) phi 0 =
      cval natZeroName (Level_substFn phi [] [])) /\
   (!S cval phi k. interp_natLit S cval phi (SUC k) =
      st_app S (cval natSuccName (Level_substFn phi [] []))
        (interp_natLit S cval phi k))`;;

let interp_charList = new_recursive_definition list_RECURSION
  `(!S cval phi. interp_charList S cval phi ([] : num list) =
      st_app S (cval listNilName (Level_substFn phi [uParamName] [LZero]))
        (cval charName (Level_substFn phi [] []))) /\
   (!S cval phi c cs. interp_charList S cval phi (CONS c cs) =
      st_app S
        (st_app S
          (st_app S (cval listConsName (Level_substFn phi [uParamName] [LZero]))
            (cval charName (Level_substFn phi [] [])))
          (st_app S (cval charOfNatName (Level_substFn phi [] []))
            (interp_natLit S cval phi c)))
        (interp_charList S cval phi cs))`;;

let interp_strLit = new_definition
  `interp_strLit S cval phi s =
     st_app S (cval stringOfListName (Level_substFn phi [] []))
       (interp_charList S cval phi s)`;;

let interp_lit = new_recursive_definition literal_RECURSION
  `(!S cval phi n. interp_lit S cval phi (LitNat n) = interp_natLit S cval phi n) /\
   (!S cval phi s. interp_lit S cval phi (LitStr s) = interp_strLit S cval phi s)`;;

let interp = new_recursive_definition expr_RECURSION
  `(!S cval env i phi rho. interp S cval env (EBVar i) phi rho = rho i) /\
   (!S cval env idx ty phi rho. interp S cval env (EFVar idx ty) phi rho = st_pt S) /\
   (!S cval env u phi rho. interp S cval env (ESort u) phi rho = st_typeU S (Level_eval phi u)) /\
   (!S cval env c us phi rho. interp S cval env (EConst c us) phi rho =
      if ?ci. Env_find env c = SOME ci then
        cval c (Level_substFn phi (cv_lparams (toConstantVal (@ci. Env_find env c = SOME ci))) us)
      else st_pt S) /\
   (!S cval env f a phi rho. interp S cval env (EApp f a) phi rho =
      st_app S (interp S cval env f phi rho) (interp S cval env a phi rho)) /\
   (!S cval env ty b phi rho. interp S cval env (ELam ty b) phi rho =
      st_lamV S (interp S cval env ty phi rho)
        (\x. interp S cval env b phi (vpush x rho))) /\
   (!S cval env ty b phi rho. interp S cval env (EForall ty b) phi rho =
      st_piV S (interp S cval env ty phi rho)
        (\x. interp S cval env b phi (vpush x rho))) /\
   (!S cval env ty v b phi rho. interp S cval env (ELet ty v b) phi rho =
      interp S cval env b phi (vpush (interp S cval env v phi rho) rho)) /\
   (!S cval env l phi rho. interp S cval env (ELit l) phi rho = interp_lit S cval phi l) /\
   (!S cval env s i sub phi rho. interp S cval env (EProj s i sub) phi rho =
      st_field S (SUC i) (interp S cval env sub phi rho))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_ECONST_SOME\n%!";;
let INTERP_ECONST_SOME = prove
 (`!S cval env phi rho c us ci.
     Env_find env c = SOME ci
     ==> interp S cval env (EConst c us) phi rho =
         cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) us)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[interp] THEN
  SUBGOAL_THEN `?ci'. Env_find env c = SOME ci'` (fun th -> REWRITE_TAC[th]) THENL
  [ASM_MESON_TAC[];
   SUBGOAL_THEN `(@ci'. Env_find env c = SOME ci') = ci` SUBST1_TAC THENL
   [ASM_MESON_TAC[option_INJ];
    REFL_TAC]]);;

(* Well-formedness of Nat and String literals in env *)
let natLit_wf = new_definition
  `natLit_wf (env : kenv) <=>
     ?ci0 ci1.
       Env_find env natZeroName = SOME ci0 /\
       cv_lparams (toConstantVal ci0) = [] /\
       Env_find env natSuccName = SOME ci1 /\
       cv_lparams (toConstantVal ci1) = []`;;

let strLit_wf = new_definition
  `strLit_wf (env : kenv) <=>
     natLit_wf env /\
     ?ciNil ciCons ciChar ciOfNat ciStr.
       Env_find env listNilName = SOME ciNil /\
       LENGTH (cv_lparams (toConstantVal ciNil)) = 1 /\
       Env_find env listConsName = SOME ciCons /\
       LENGTH (cv_lparams (toConstantVal ciCons)) = 1 /\
       Env_find env charName = SOME ciChar /\
       cv_lparams (toConstantVal ciChar) = [] /\
       Env_find env charOfNatName = SOME ciOfNat /\
       cv_lparams (toConstantVal ciOfNat) = [] /\
       Env_find env stringOfListName = SOME ciStr /\
       cv_lparams (toConstantVal ciStr) = []`;;

let WellDenoted_lit = new_recursive_definition literal_RECURSION
  `(!env n. WellDenoted_lit env (LitNat n) <=> natLit_wf env) /\
   (!env s. WellDenoted_lit env (LitStr s) <=> strLit_wf env)`;;

(* Structural WellDenoted predicate *)
let WellDenoted = new_recursive_definition expr_RECURSION
  `(!S cval env i phi rho. WellDenoted S cval env (EBVar i) phi rho <=> T) /\
   (!S cval env idx ty phi rho. WellDenoted S cval env (EFVar idx ty) phi rho <=> F) /\
   (!S cval env u phi rho. WellDenoted S cval env (ESort u) phi rho <=> T) /\
   (!S cval env c us phi rho. WellDenoted S cval env (EConst c us) phi rho <=>
      ?ci. Env_find env c = SOME ci /\
           LENGTH us = LENGTH (cv_lparams (toConstantVal ci))) /\
   (!S cval env f a phi rho. WellDenoted S cval env (EApp f a) phi rho <=>
      WellDenoted S cval env f phi rho /\
      WellDenoted S cval env a phi rho) /\
   (!S cval env A b phi rho. WellDenoted S cval env (ELam A b) phi rho <=>
      WellDenoted S cval env A phi rho /\
      (!x. st_mem S x (interp S cval env A phi rho)
           ==> WellDenoted S cval env b phi (vpush x rho))) /\
   (!S cval env A B phi rho. WellDenoted S cval env (EForall A B) phi rho <=>
      WellDenoted S cval env A phi rho /\
      (!x. st_mem S x (interp S cval env A phi rho)
           ==> WellDenoted S cval env B phi (vpush x rho))) /\
   (!S cval env ty v b phi rho. WellDenoted S cval env (ELet ty v b) phi rho <=>
      WellDenoted S cval env v phi rho /\
      WellDenoted S cval env b phi (vpush (interp S cval env v phi rho) rho)) /\
   (!S cval env l phi rho. WellDenoted S cval env (ELit l) phi rho <=>
      WellDenoted_lit env l) /\
   (!S cval env tn i sub phi rho. WellDenoted S cval env (EProj tn i sub) phi rho <=>
      (?entry. Env_findProj env tn i = SOME entry) /\
      WellDenoted S cval env sub phi rho)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_NATLIT_OF_WF\n%!";;
let DENOTES_NATLIT_OF_WF = prove
 (`!n S cval env phi rho.
     natLit_wf env
     ==> Denotes S cval env phi rho (natLitToConstructor n) (interp_natLit S cval phi n)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[natLit_wf; natLitToConstructor; interp_natLit] THEN
  STRIP_TAC THENL
  [MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`; `natZeroName`; `[]:klevel list`; `ci0:constant_info`]
             (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
   ASM_REWRITE_TAC[LENGTH];
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
   CONJ_TAC THENL
   [MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`; `natSuccName`; `[]:klevel list`; `ci1:constant_info`]
              (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
    ASM_REWRITE_TAC[LENGTH];
    MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))))))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[natLit_wf] THEN ASM_MESON_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_CHARLIST_OF_WF\n%!";;
let DENOTES_CHARLIST_OF_WF = prove
 (`!cs S cval env phi rho.
     strLit_wf env
     ==> Denotes S cval env phi rho (charListToConstructor cs) (interp_charList S cval phi cs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[strLit_wf; charListToConstructor; interp_charList] THEN
  STRIP_TAC THENL
  [MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN CONJ_TAC THENL
   [MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`; `listNilName`; `[LZero]`; `ciNil:constant_info`]
              (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
    ASM_REWRITE_TAC[LENGTH; GSYM ONE; LEVEL_SUBSTFN_ZERO_SINGLE];
    MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`; `charName`; `[]:klevel list`; `ciChar:constant_info`]
              (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
    ASM_REWRITE_TAC[LENGTH; GSYM ONE; LEVEL_SUBSTFN_ZERO_SINGLE]];
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN CONJ_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN CONJ_TAC THENL
    [MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN CONJ_TAC THENL
     [MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                      `phi:kname->num`; `rho:num->V`; `listConsName`; `[LZero]`; `ciCons:constant_info`]
                (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
      ASM_REWRITE_TAC[LENGTH; GSYM ONE; LEVEL_SUBSTFN_ZERO_SINGLE];
      MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                      `phi:kname->num`; `rho:num->V`; `charName`; `[]:klevel list`; `ciChar:constant_info`]
                (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
      ASM_REWRITE_TAC[LENGTH; GSYM ONE; LEVEL_SUBSTFN_ZERO_SINGLE]];
     MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN CONJ_TAC THENL
     [MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                      `phi:kname->num`; `rho:num->V`; `charOfNatName`; `[]:klevel list`; `ciOfNat:constant_info`]
                (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
      ASM_REWRITE_TAC[LENGTH; GSYM ONE; LEVEL_SUBSTFN_ZERO_SINGLE];
      MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))))))) THEN
      MATCH_MP_TAC DENOTES_NATLIT_OF_WF THEN ASM_REWRITE_TAC[]]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[strLit_wf] THEN ASM_MESON_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_STRLIT_OF_WF\n%!";;
let DENOTES_STRLIT_OF_WF = prove
 (`!s S cval env phi rho.
     strLit_wf env
     ==> Denotes S cval env phi rho (strLitToConstructor s) (interp_strLit S cval phi s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ASSUME `strLit_wf env`) THEN REWRITE_TAC[strLit_wf; strLitToConstructor; interp_strLit] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN CONJ_TAC THENL
  [MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`; `stringOfListName`; `[]:klevel list`; `ciStr:constant_info`]
             (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
   ASM_REWRITE_TAC[LENGTH];
   MATCH_MP_TAC DENOTES_CHARLIST_OF_WF THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_LIT_OF_WF\n%!";;
let DENOTES_LIT_OF_WF = prove
 (`!l S cval env phi rho.
     WellDenoted_lit env l
     ==> Denotes S cval env phi rho (ELit l) (interp_lit S cval phi l)`,
  MATCH_MP_TAC literal_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted_lit; interp_lit] THENL
  [DISCH_TAC THEN
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))))))) THEN
   MATCH_MP_TAC DENOTES_NATLIT_OF_WF THEN ASM_REWRITE_TAC[];
   DISCH_TAC THEN
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES))))))))) THEN
   MATCH_MP_TAC DENOTES_STRLIT_OF_WF THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_OF_WELLDENOTED\n%!";;
let DENOTES_OF_WELLDENOTED = prove
 (`!e S cval env phi rho.
     WellDenoted S cval env e phi rho
     ==> Denotes S cval env phi rho e (interp S cval env e phi rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[WellDenoted; interp; DENOTES_RULES];
   REWRITE_TAC[WellDenoted];
   REWRITE_TAC[WellDenoted; interp; DENOTES_RULES];
   REWRITE_TAC[WellDenoted] THEN STRIP_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`; `a0:kname`; `a1:klevel list`; `ci:constant_info`]
             INTERP_ECONST_SOME) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES))) THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))) THEN
   ASM_SIMP_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES))))) THEN
   ASM_SIMP_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES)))))) THEN
   ASM_SIMP_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES))))))) THEN
   EXISTS_TAC `interp S cval env a1 phi rho` THEN ASM_SIMP_TAC[];
   REWRITE_TAC[WellDenoted; interp; DENOTES_LIT_OF_WF];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   MATCH_MP_TAC (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 DENOTES_RULES))))))))) THEN
   EXISTS_TAC `entry:proj_entry` THEN ASM_SIMP_TAC[]]);;

(* Full two-regime WellDenoted_full predicate matching Rocq Semantics.v *)
let WellDenoted_full = new_recursive_definition expr_RECURSION
  `(!S cval env i phi rho. WellDenoted_full S cval env (EBVar i) phi rho <=> T) /\
   (!S cval env idx ty phi rho. WellDenoted_full S cval env (EFVar idx ty) phi rho <=> F) /\
   (!S cval env u phi rho. WellDenoted_full S cval env (ESort u) phi rho <=> T) /\
   (!S cval env c us phi rho. WellDenoted_full S cval env (EConst c us) phi rho <=>
      ?ci. Env_find env c = SOME ci /\ LENGTH us = LENGTH (cv_lparams (toConstantVal ci))) /\
   (!S cval env f a phi rho. WellDenoted_full S cval env (EApp f a) phi rho <=>
      WellDenoted_full S cval env f phi rho /\
      WellDenoted_full S cval env a phi rho /\
      ~(interp S cval env f phi rho = st_pt S /\
        ?x. st_mem S x (st_app S (interp S cval env f phi rho) (interp S cval env a phi rho)))) /\
   (!S cval env A b phi rho. WellDenoted_full S cval env (ELam A b) phi rho <=>
      WellDenoted_full S cval env A phi rho /\
      st_IsTy S (interp S cval env A phi rho) /\
      (!x. st_mem S x (interp S cval env A phi rho)
           ==> WellDenoted_full S cval env b phi (vpush x rho))) /\
   (!S cval env A B phi rho. WellDenoted_full S cval env (EForall A B) phi rho <=>
      WellDenoted_full S cval env A phi rho /\
      st_IsTy S (interp S cval env A phi rho) /\
      (!x. st_mem S x (interp S cval env A phi rho)
           ==> WellDenoted_full S cval env B phi (vpush x rho) /\
               st_IsTy S (interp S cval env B phi (vpush x rho)))) /\
   (!S cval env ty v b phi rho. WellDenoted_full S cval env (ELet ty v b) phi rho <=>
      WellDenoted_full S cval env v phi rho /\
      WellDenoted_full S cval env b phi (vpush (interp S cval env v phi rho) rho)) /\
   (!S cval env l phi rho. WellDenoted_full S cval env (ELit l) phi rho <=>
      WellDenoted_lit env l) /\
   (!S cval env tn i sub phi rho. WellDenoted_full S cval env (EProj tn i sub) phi rho <=>
      (?entry. Env_findProj env tn i = SOME entry) /\
      WellDenoted_full S cval env sub phi rho)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WELLDENOTED_FULL_IMP_WELLDENOTED\n%!";;
let WELLDENOTED_FULL_IMP_WELLDENOTED = prove
 (`!e S cval env phi rho.
     WellDenoted_full S cval env e phi rho ==> WellDenoted S cval env e phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[WellDenoted_full; WellDenoted] THEN SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DENOTES_OF_WELLDENOTED_FULL\n%!";;
let DENOTES_OF_WELLDENOTED_FULL = prove
 (`!e S cval env phi rho.
     WellDenoted_full S cval env e phi rho
     ==> Denotes S cval env phi rho e (interp S cval env e phi rho)`,
  MESON_TAC[WELLDENOTED_FULL_IMP_WELLDENOTED; DENOTES_OF_WELLDENOTED]);;

(* Extensionality, de Bruijn lifting, substitution, and level instantiation for interp & WellDenoted *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] VPUSH_EXT\n%!";;
let VPUSH_EXT = prove
 (`!x:V rho1 rho2 i.
     (!j. rho1 j = rho2 j)
     ==> vpush x rho1 i = vpush x rho2 i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN SIMP_TAC[vpush]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] VPUSH_EXT_LT\n%!";;
let VPUSH_EXT_LT = prove
 (`!x:V k rho1 rho2 i.
     (!j. j < k ==> rho1 j = rho2 j) /\ i < SUC k
     ==> vpush x rho1 i = vpush x rho2 i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN SIMP_TAC[vpush; LT_SUC]);;




let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_EXT\n%!";;
let INTERP_EXT = prove
 (`!e S cval env phi rho1 rho2.
     (!i. rho1 i = rho2 i)
     ==> interp S cval env e phi rho1 = interp S cval env e phi rho2`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [SIMP_TAC[interp];
   SIMP_TAC[interp];
   SIMP_TAC[interp];
   SIMP_TAC[interp];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[interp] THEN BINOP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[interp] THEN
   SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ST_LAMV_CONGR THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC VPUSH_EXT THEN ASM_REWRITE_TAC[]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[interp] THEN
   SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ST_PIV_CONGR THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC VPUSH_EXT THEN ASM_REWRITE_TAC[]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[interp] THEN
   SUBGOAL_THEN `interp S cval env a1 phi rho1 = interp S cval env a1 phi rho2` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC VPUSH_EXT THEN ASM_REWRITE_TAC[]];
   SIMP_TAC[interp];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[interp] THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WELLDENOTED_EXT\n%!";;
let WELLDENOTED_EXT = prove
 (`!e S cval env phi rho1 rho2.
     (!i. rho1 i = rho2 i)
     ==> (WellDenoted S cval env e phi rho1 <=> WellDenoted S cval env e phi rho2)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[WellDenoted];
   REWRITE_TAC[WellDenoted];
   REWRITE_TAC[WellDenoted];
   REWRITE_TAC[WellDenoted];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[WellDenoted] THEN BINOP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WellDenoted] THEN
   SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN ASM_REWRITE_TAC[];
    BINOP_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
     FIRST_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN
     MATCH_MP_TAC VPUSH_EXT THEN ASM_REWRITE_TAC[]]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WellDenoted] THEN
   SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN ASM_REWRITE_TAC[];
    BINOP_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
     FIRST_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN
     MATCH_MP_TAC VPUSH_EXT THEN ASM_REWRITE_TAC[]]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WellDenoted] THEN
   SUBGOAL_THEN `interp S cval env a1 phi rho1 = interp S cval env a1 phi rho2` SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN ASM_REWRITE_TAC[];
    BINOP_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     FIRST_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN
     MATCH_MP_TAC VPUSH_EXT THEN ASM_REWRITE_TAC[]]];
   REWRITE_TAC[WellDenoted];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WellDenoted] THEN
   AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_LIFTN\n%!";;
let INTERP_LIFTN = prove
 (`!e S cval env phi n k rho.
     interp S cval env (liftN n k e) phi rho =
     interp S cval env e phi (shiftE n k rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[liftN; interp; shiftE] THEN COND_CASES_TAC THEN REWRITE_TAC[interp];
   REWRITE_TAC[liftN; interp];
   REWRITE_TAC[liftN; interp];
   REWRITE_TAC[liftN; interp];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; interp] THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; interp] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC ST_LAMV_CONGR THEN REPEAT STRIP_TAC THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTERP_EXT THEN
   REWRITE_TAC[GSYM VPUSH_SHIFTE];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; interp] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC ST_PIV_CONGR THEN REPEAT STRIP_TAC THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTERP_EXT THEN
   REWRITE_TAC[GSYM VPUSH_SHIFTE];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; interp] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[GSYM VPUSH_SHIFTE];
   REWRITE_TAC[liftN; interp];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; interp] THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WELLDENOTED_LIFTN\n%!";;
let WELLDENOTED_LIFTN = prove
 (`!e S cval env phi n k rho.
     WellDenoted S cval env (liftN n k e) phi rho <=>
     WellDenoted S cval env e phi (shiftE n k rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[liftN; WellDenoted] THEN COND_CASES_TAC THEN REWRITE_TAC[WellDenoted];
   REWRITE_TAC[liftN; WellDenoted];
   REWRITE_TAC[liftN; WellDenoted];
   REWRITE_TAC[liftN; WellDenoted];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; WellDenoted] THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; WellDenoted; INTERP_LIFTN] THEN
   ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
   MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[GSYM VPUSH_SHIFTE];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; WellDenoted; INTERP_LIFTN] THEN
   ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
   MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[GSYM VPUSH_SHIFTE];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; WellDenoted; INTERP_LIFTN] THEN
   ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
   MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[GSYM VPUSH_SHIFTE];
   REWRITE_TAC[liftN; WellDenoted];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[liftN; WellDenoted] THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_INST\n%!";;
let INTERP_INST = prove
 (`!e S cval env phi a k rho.
     interp S cval env (inst e a k) phi rho =
     interp S cval env e phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[inst; interp; instE] THEN
   COND_CASES_TAC THEN REWRITE_TAC[interp] THEN
   COND_CASES_TAC THEN REWRITE_TAC[interp; INTERP_LIFTN];
   REWRITE_TAC[inst; interp];
   REWRITE_TAC[inst; interp];
   REWRITE_TAC[inst; interp];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[inst; interp] THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[inst; interp] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC ST_LAMV_CONGR THEN REPEAT STRIP_TAC THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTERP_EXT THEN GEN_TAC THEN
   SUBGOAL_THEN
     `interp S cval env a phi (shiftE (SUC k) 0 (vpush x rho)) =
      interp S cval env a phi (shiftE k 0 rho)`
     SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
    REWRITE_TAC[GSYM VPUSH_INSTE]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[inst; interp] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC ST_PIV_CONGR THEN REPEAT STRIP_TAC THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTERP_EXT THEN GEN_TAC THEN
   SUBGOAL_THEN
     `interp S cval env a phi (shiftE (SUC k) 0 (vpush x rho)) =
      interp S cval env a phi (shiftE k 0 rho)`
     SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
    REWRITE_TAC[GSYM VPUSH_INSTE]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[inst; interp] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC INTERP_EXT THEN GEN_TAC THEN
   SUBGOAL_THEN
     `interp S cval env a phi (shiftE (SUC k) 0 (vpush (interp S cval env a1 phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho)) rho)) =
      interp S cval env a phi (shiftE k 0 rho)`
     SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
    REWRITE_TAC[GSYM VPUSH_INSTE]];
   REWRITE_TAC[inst; interp];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[inst; interp] THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_INST0\n%!";;
let INTERP_INST0 = prove
 (`!b a S cval env phi rho.
     interp S cval env (inst0 b a) phi rho =
     interp S cval env b phi (vpush (interp S cval env a phi rho) rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[inst0; INTERP_INST] THEN
  MATCH_MP_TAC INTERP_EXT THEN GEN_TAC THEN
  SUBGOAL_THEN `interp S cval env a phi (shiftE 0 0 rho) = interp S cval env a phi rho` SUBST1_TAC THENL
  [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_ZERO];
   REWRITE_TAC[INSTE_ZERO]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WELLDENOTED_INST\n%!";;
let WELLDENOTED_INST = prove
 (`!e S cval env phi a k rho.
     WellDenoted S cval env a phi (shiftE k 0 rho)
     ==> (WellDenoted S cval env (inst e a k) phi rho <=>
          WellDenoted S cval env e phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [DISCH_TAC THEN REWRITE_TAC[inst; WellDenoted] THEN
   COND_CASES_TAC THEN REWRITE_TAC[WellDenoted] THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[WellDenoted; WELLDENOTED_LIFTN];
   REWRITE_TAC[inst; WellDenoted];
   REWRITE_TAC[inst; WellDenoted];
   REWRITE_TAC[inst; WellDenoted];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[inst; WellDenoted] THEN BINOP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[inst; WellDenoted; INTERP_INST] THEN
   BINOP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
      `WellDenoted S cval env (inst a1 a (SUC k)) phi (vpush x rho) <=>
       WellDenoted S cval env a1 phi (instE (interp S cval env a phi (shiftE (SUC k) 0 (vpush x rho))) (SUC k) (vpush x rho))`
      SUBST1_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN
     SUBGOAL_THEN `WellDenoted S cval env a phi (shiftE (SUC k) 0 (vpush x rho)) <=>
                   WellDenoted S cval env a phi (shiftE k 0 rho)`
       SUBST1_TAC THENL
     [MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
      ASM_REWRITE_TAC[]];
     MATCH_MP_TAC WELLDENOTED_EXT THEN GEN_TAC THEN
     SUBGOAL_THEN
       `interp S cval env a phi (shiftE (SUC k) 0 (vpush x rho)) =
        interp S cval env a phi (shiftE k 0 rho)`
       SUBST1_TAC THENL
     [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
      REWRITE_TAC[GSYM VPUSH_INSTE]]]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[inst; WellDenoted; INTERP_INST] THEN
   BINOP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
      `WellDenoted S cval env (inst a1 a (SUC k)) phi (vpush x rho) <=>
       WellDenoted S cval env a1 phi (instE (interp S cval env a phi (shiftE (SUC k) 0 (vpush x rho))) (SUC k) (vpush x rho))`
      SUBST1_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN
     SUBGOAL_THEN `WellDenoted S cval env a phi (shiftE (SUC k) 0 (vpush x rho)) <=>
                   WellDenoted S cval env a phi (shiftE k 0 rho)`
       SUBST1_TAC THENL
     [MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
      ASM_REWRITE_TAC[]];
     MATCH_MP_TAC WELLDENOTED_EXT THEN GEN_TAC THEN
     SUBGOAL_THEN
       `interp S cval env a phi (shiftE (SUC k) 0 (vpush x rho)) =
        interp S cval env a phi (shiftE k 0 rho)`
       SUBST1_TAC THENL
     [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
      REWRITE_TAC[GSYM VPUSH_INSTE]]]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[inst; WellDenoted; INTERP_INST] THEN
   BINOP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
      `WellDenoted S cval env (inst a2 a (SUC k)) phi (vpush (interp S cval env a1 phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho)) rho) <=>
       WellDenoted S cval env a2 phi (instE (interp S cval env a phi (shiftE (SUC k) 0 (vpush (interp S cval env a1 phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho)) rho))) (SUC k) (vpush (interp S cval env a1 phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho)) rho))`
      SUBST1_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN
     SUBGOAL_THEN
       `WellDenoted S cval env a phi (shiftE (SUC k) 0 (vpush (interp S cval env a1 phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho)) rho)) <=>
        WellDenoted S cval env a phi (shiftE k 0 rho)`
       SUBST1_TAC THENL
     [MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
      ASM_REWRITE_TAC[]];
     MATCH_MP_TAC WELLDENOTED_EXT THEN GEN_TAC THEN
     SUBGOAL_THEN
       `interp S cval env a phi (shiftE (SUC k) 0 (vpush (interp S cval env a1 phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho)) rho)) =
        interp S cval env a phi (shiftE k 0 rho)`
       SUBST1_TAC THENL
     [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH];
      REWRITE_TAC[GSYM VPUSH_INSTE]]]];
   REWRITE_TAC[inst; WellDenoted];
   STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[inst; WellDenoted] THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WELLDENOTED_INST0\n%!";;
let WELLDENOTED_INST0 = prove
 (`!b a S cval env phi rho.
     WellDenoted S cval env a phi rho
     ==> (WellDenoted S cval env (inst0 b a) phi rho <=>
          WellDenoted S cval env b phi (vpush (interp S cval env a phi rho) rho))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[inst0] THEN
  SUBGOAL_THEN
    `WellDenoted S cval env (inst b a 0) phi rho <=>
     WellDenoted S cval env b phi (instE (interp S cval env a phi (shiftE 0 0 rho)) 0 rho)`
    SUBST1_TAC THENL
  [MATCH_MP_TAC WELLDENOTED_INST THEN
   SUBGOAL_THEN `WellDenoted S cval env a phi (shiftE 0 0 rho) <=>
                 WellDenoted S cval env a phi rho`
     SUBST1_TAC THENL
   [MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[SHIFTE_ZERO];
    ASM_REWRITE_TAC[]];
   MATCH_MP_TAC WELLDENOTED_EXT THEN GEN_TAC THEN
   SUBGOAL_THEN `interp S cval env a phi (shiftE 0 0 rho) = interp S cval env a phi rho` SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_ZERO];
    REWRITE_TAC[INSTE_ZERO]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_CLOSED\n%!";;
let INTERP_CLOSED = prove
 (`!e k S cval env phi rho1 rho2.
     looseBVarsBounded k e /\ (!i. i < k ==> rho1 i = rho2 i)
     ==> interp S cval env e phi rho1 = interp S cval env e phi rho2`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[looseBVarsBounded; interp] THEN SIMP_TAC[];
   REWRITE_TAC[looseBVarsBounded; interp];
   REWRITE_TAC[looseBVarsBounded; interp];
   REWRITE_TAC[looseBVarsBounded; interp];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[looseBVarsBounded; interp] THEN
   STRIP_TAC THEN BINOP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
   EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[looseBVarsBounded; interp] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ST_LAMV_CONGR THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC k` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VPUSH_EXT_LT THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[looseBVarsBounded; interp] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ST_PIV_CONGR THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC k` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VPUSH_EXT_LT THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[looseBVarsBounded; interp] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN `interp S cval env a1 phi rho1 = interp S cval env a1 phi rho2` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC k` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VPUSH_EXT_LT THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]];
   REWRITE_TAC[looseBVarsBounded; interp];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[looseBVarsBounded; interp] THEN
   STRIP_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
   EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_CLOSED_0\n%!";;
let INTERP_CLOSED_0 = prove
 (`!e S cval env phi rho1 rho2.
     looseBVarsBounded 0 e
     ==> interp S cval env e phi rho1 = interp S cval env e phi rho2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTERP_CLOSED THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LT]);;

let sortTeleVal = new_recursive_definition expr_RECURSION
  `(!S cval env i phi rho. sortTeleVal S cval env (EBVar i) phi rho = st_empty S) /\
   (!S cval env idx ty phi rho. sortTeleVal S cval env (EFVar idx ty) phi rho = st_empty S) /\
   (!S cval env u phi rho. sortTeleVal S cval env (ESort u) phi rho = st_empty S) /\
   (!S cval env c us phi rho. sortTeleVal S cval env (EConst c us) phi rho = st_empty S) /\
   (!S cval env f a phi rho. sortTeleVal S cval env (EApp f a) phi rho = st_empty S) /\
   (!S cval env A b phi rho. sortTeleVal S cval env (ELam A b) phi rho = st_empty S) /\
   (!S cval env A B phi rho.
      sortTeleVal S cval env (EForall A B) phi rho =
      st_lamV S (interp S cval env A phi rho)
        (\x. sortTeleVal S cval env B phi (vpush x rho))) /\
   (!S cval env ty v b phi rho. sortTeleVal S cval env (ELet ty v b) phi rho = st_empty S) /\
   (!S cval env l phi rho. sortTeleVal S cval env (ELit l) phi rho = st_empty S) /\
   (!S cval env tn i sub phi rho. sortTeleVal S cval env (EProj tn i sub) phi rho = st_empty S)`;;

let IsSortTeleTy = new_recursive_definition expr_RECURSION
  `(!S cval env i phi rho. IsSortTeleTy S cval env (EBVar i) phi rho <=> F) /\
   (!S cval env idx ty phi rho. IsSortTeleTy S cval env (EFVar idx ty) phi rho <=> F) /\
   (!S cval env u phi rho. IsSortTeleTy S cval env (ESort u) phi rho <=> T) /\
   (!S cval env c us phi rho. IsSortTeleTy S cval env (EConst c us) phi rho <=> F) /\
   (!S cval env f a phi rho. IsSortTeleTy S cval env (EApp f a) phi rho <=> F) /\
   (!S cval env A b phi rho. IsSortTeleTy S cval env (ELam A b) phi rho <=> F) /\
   (!S cval env A B phi rho.
      IsSortTeleTy S cval env (EForall A B) phi rho <=>
      (!x. st_mem S x (interp S cval env A phi rho)
           ==> IsSortTeleTy S cval env B phi (vpush x rho))) /\
   (!S cval env ty v b phi rho. IsSortTeleTy S cval env (ELet ty v b) phi rho <=> F) /\
   (!S cval env l phi rho. IsSortTeleTy S cval env (ELit l) phi rho <=> F) /\
   (!S cval env tn i sub phi rho. IsSortTeleTy S cval env (EProj tn i sub) phi rho <=> F)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ISSORTTELE_IMP_ISSORTTELETY\n%!";;
let ISSORTTELE_IMP_ISSORTTELETY = prove
 (`!T S cval env phi rho.
     isSortTele T ==> IsSortTeleTy S cval env T phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[isSortTele; IsSortTeleTy] THEN SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ISSORTTELETY_MEM\n%!";;
let ISSORTTELETY_MEM = prove
 (`!T S cval env phi rho.
     SetTheory S /\ IsSortTeleTy S cval env T phi rho
     ==> st_IsTy S (interp S cval env T phi rho) /\
         st_mem S (sortTeleVal S cval env T phi rho) (interp S cval env T phi rho)`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[IsSortTeleTy; sortTeleVal; interp] THEN REPEAT CONJ_TAC THENL
  [SIMP_TAC[ST_ISTY_TYPEU; ST_EMPTY_MEM_TYPEU];
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   ASM_SIMP_TAC[ST_ISTY_PIV] THEN
   MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SORTTELEVAL_BOUNDED_EXT\n%!";;
let SORTTELEVAL_BOUNDED_EXT = prove
 (`!T k S cval env phi rho1 rho2.
     looseBVarsBounded k T /\
     (!i. i < k ==> rho1 i = rho2 i)
     ==> sortTeleVal S cval env T phi rho1 = sortTeleVal S cval env T phi rho2`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[sortTeleVal; looseBVarsBounded] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
  [MATCH_MP_TAC INTERP_CLOSED THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
   MATCH_MP_TAC ST_LAMV_CONGR THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC k` THEN ASM_REWRITE_TAC[] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC VPUSH_EXT_LT THEN
   EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SORTTELEVAL_CLOSED_0\n%!";;
let SORTTELEVAL_CLOSED_0 = prove
 (`!T S cval env phi rho1 rho2.
     looseBVarsBounded 0 T
     ==> sortTeleVal S cval env T phi rho1 = sortTeleVal S cval env T phi rho2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SORTTELEVAL_BOUNDED_EXT THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LT]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBSTFN_NIL_EQ\n%!";;
let LEVEL_SUBSTFN_NIL_EQ = prove
 (`!phi. Level_substFn phi [] [] = (\n:kname. 0)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_EVAL]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBSTFN_ZERO_ONE_EQ\n%!";;
let LEVEL_SUBSTFN_ZERO_ONE_EQ = prove
 (`!phi. Level_substFn phi [uParamName] [LZero] = (\n:kname. 0)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[LEVEL_EVAL]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBSTFN_COMP_EQ\n%!";;
let LEVEL_SUBSTFN_COMP_EQ = prove
 (`!phi ks ls p us.
     Level_substFn (Level_substFn phi ks ls) p us =
     Level_substFn phi p (MAP (Level_subst ks ls) us)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; LEVEL_SUBSTFN_COMP]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_NATLIT_PHI_CONGR\n%!";;
let INTERP_NATLIT_PHI_CONGR = prove
 (`!S cval phi1 phi2 n.
     interp_natLit S cval phi1 n = interp_natLit S cval phi2 n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[interp_natLit; LEVEL_SUBSTFN_NIL_EQ]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_CHARLIST_PHI_CONGR\n%!";;
let INTERP_CHARLIST_PHI_CONGR = prove
 (`!S cval phi1 phi2 cs.
     interp_charList S cval phi1 cs = interp_charList S cval phi2 cs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[interp_charList; LEVEL_SUBSTFN_NIL_EQ;
                  LEVEL_SUBSTFN_ZERO_ONE_EQ] THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `phi1:kname->num`; `phi2:kname->num`; `h:num`] INTERP_NATLIT_PHI_CONGR) THEN
  SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_STRLIT_PHI_CONGR\n%!";;
let INTERP_STRLIT_PHI_CONGR = prove
 (`!S cval phi1 phi2 s.
     interp_strLit S cval phi1 s = interp_strLit S cval phi2 s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[interp_strLit; LEVEL_SUBSTFN_NIL_EQ] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC INTERP_CHARLIST_PHI_CONGR);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_LIT_PHI_CONGR\n%!";;
let INTERP_LIT_PHI_CONGR = prove
 (`!l S cval phi1 phi2.
     interp_lit S cval phi1 l = interp_lit S cval phi2 l`,
  MATCH_MP_TAC literal_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[interp_lit] THENL
  [MATCH_ACCEPT_TAC INTERP_NATLIT_PHI_CONGR;
   MATCH_ACCEPT_TAC INTERP_STRLIT_PHI_CONGR]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_INSTL\n%!";;
let INTERP_INSTL = prove
 (`!e S cval env phi ks ls rho.
     interp S cval env (instL ks ls e) phi rho =
     interp S cval env e (Level_substFn phi ks ls) rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[instL; interp];
   REWRITE_TAC[instL; interp];
   REWRITE_TAC[instL; interp; LEVEL_EVAL_SUBST];
   REWRITE_TAC[instL; interp; LEVEL_SUBSTFN_COMP_EQ];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; interp] THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; interp] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC ST_LAMV_CONGR THEN ASM_SIMP_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; interp] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC ST_PIV_CONGR THEN ASM_SIMP_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; interp] THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[instL; interp] THEN MATCH_ACCEPT_TAC INTERP_LIT_PHI_CONGR;
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; interp] THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WELLDENOTED_INSTL\n%!";;
let WELLDENOTED_INSTL = prove
 (`!e S cval env phi ks ls rho.
     WellDenoted S cval env (instL ks ls e) phi rho <=>
     WellDenoted S cval env e (Level_substFn phi ks ls) rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[instL; WellDenoted];
   REWRITE_TAC[instL; WellDenoted];
   REWRITE_TAC[instL; WellDenoted];
   REWRITE_TAC[instL; WellDenoted; LENGTH_MAP];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; WellDenoted] THEN ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; WellDenoted; INTERP_INSTL] THEN
   ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; WellDenoted; INTERP_INSTL] THEN
   ASM_REWRITE_TAC[];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; WellDenoted; INTERP_INSTL] THEN
   ASM_REWRITE_TAC[];
   REWRITE_TAC[instL; WellDenoted];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[instL; WellDenoted] THEN ASM_REWRITE_TAC[]]);;

(* Environment extension and frame preservation *)
let extend_cval = new_definition
  `extend_cval (nm : kname) (val_fn : (kname -> num) -> V)
     (cval : kname -> (kname -> num) -> V) (c : kname) (phi : kname -> num) =
     if c = nm then val_fn phi else cval c phi`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EXTEND_CVAL_SAME\n%!";;
let EXTEND_CVAL_SAME = prove
 (`!nm val_fn cval phi. extend_cval nm val_fn cval nm phi = val_fn phi`,
  REWRITE_TAC[extend_cval]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EXTEND_CVAL_OTHER\n%!";;
let EXTEND_CVAL_OTHER = prove
 (`!nm val_fn cval c phi.
     ~(c = nm) ==> extend_cval nm val_fn cval c phi = cval c phi`,
  SIMP_TAC[extend_cval]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ENV_FIND_PREPEND_SAME\n%!";;
let ENV_FIND_PREPEND_SAME = prove
 (`!ci cs. find_const (CONS ci cs) (ci_name ci) = SOME ci`,
  REWRITE_TAC[find_const]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ENV_FIND_PREPEND_OTHER\n%!";;
let ENV_FIND_PREPEND_OTHER = prove
 (`!ci cs c. ~(ci_name ci = c) ==> find_const (CONS ci cs) c = find_const cs c`,
  SIMP_TAC[find_const]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ENV_FIND_NONE_NE\n%!";;
let ENV_FIND_NONE_NE = prove
 (`!env nm c ci.
     Env_find env nm = NONE /\ Env_find env c = SOME ci
     ==> ~(c = nm)`,
  REPEAT STRIP_TAC THEN POP_ASSUM SUBST_ALL_TAC THEN
  ASM_MESON_TAC[distinctness "option"]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ENV_FIND_EXTEND_SOME\n%!";;
let ENV_FIND_EXTEND_SOME = prove
 (`!env ci projs c info.
     Env_find env (ci_name ci) = NONE /\
     Env_find env c = SOME info
     ==> Env_find (MK_env (CONS ci (env_consts env)) projs) c = SOME info`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENV_FIND; env_consts; find_const] THEN
  COND_CASES_TAC THENL
  [ASM_MESON_TAC[ENV_FIND_NONE_NE];
   ASM_REWRITE_TAC[GSYM ENV_FIND]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_NATLIT_EXTEND\n%!";;
let INTERP_NATLIT_EXTEND = prove
 (`!n S cval env ci val_fn phi.
     Env_find env (ci_name ci) = NONE /\
     natLit_wf env
     ==> interp_natLit S (extend_cval (ci_name ci) val_fn cval) phi n =
         interp_natLit S cval phi n`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[natLit_wf; interp_natLit] THEN
  STRIP_TAC THENL
  [SUBGOAL_THEN `~(natZeroName = ci_name ci)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ENV_FIND_NONE_NE];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER]];
   SUBGOAL_THEN `~(natSuccName = ci_name ci)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ENV_FIND_NONE_NE];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[natLit_wf] THEN
    ASM_MESON_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_CHARLIST_EXTEND\n%!";;
let INTERP_CHARLIST_EXTEND = prove
 (`!cs S cval env ci val_fn phi.
     Env_find env (ci_name ci) = NONE /\
     strLit_wf env
     ==> interp_charList S (extend_cval (ci_name ci) val_fn cval) phi cs =
         interp_charList S cval phi cs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[strLit_wf; interp_charList] THEN
  STRIP_TAC THENL
  [SUBGOAL_THEN `~(listNilName = ci_name ci) /\ ~(charName = ci_name ci)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_MESON_TAC[ENV_FIND_NONE_NE];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER]];
   SUBGOAL_THEN
     `~(listConsName = ci_name ci) /\ ~(charName = ci_name ci) /\ ~(charOfNatName = ci_name ci)`
     STRIP_ASSUME_TAC THENL
   [ REPEAT CONJ_TAC THEN ASM_MESON_TAC[ENV_FIND_NONE_NE];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN
    SUBGOAL_THEN `interp_natLit S (extend_cval (ci_name ci) val_fn cval) phi h = interp_natLit S cval phi h` SUBST1_TAC THENL
    [MATCH_MP_TAC INTERP_NATLIT_EXTEND THEN ASM_MESON_TAC[];
     AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
     REWRITE_TAC[strLit_wf] THEN ASM_MESON_TAC[]]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_STRLIT_EXTEND\n%!";;
let INTERP_STRLIT_EXTEND = prove
 (`!s S cval env ci val_fn phi.
     Env_find env (ci_name ci) = NONE /\
     strLit_wf env
     ==> interp_strLit S (extend_cval (ci_name ci) val_fn cval) phi s =
         interp_strLit S cval phi s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ASSUME `Env_find env (ci_name ci) = NONE /\ strLit_wf env`) THEN
  REWRITE_TAC[strLit_wf; interp_strLit] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(stringOfListName = ci_name ci)` ASSUME_TAC THENL
  [ASM_MESON_TAC[ENV_FIND_NONE_NE];
   ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN AP_TERM_TAC THEN
   MATCH_MP_TAC INTERP_CHARLIST_EXTEND THEN ASM_MESON_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_LIT_EXTEND\n%!";;
let INTERP_LIT_EXTEND = prove
 (`!l S cval env ci val_fn phi.
     Env_find env (ci_name ci) = NONE /\
     WellDenoted_lit env l
     ==> interp_lit S (extend_cval (ci_name ci) val_fn cval) phi l =
         interp_lit S cval phi l`,
  MATCH_MP_TAC literal_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted_lit; interp_lit] THENL
  [REWRITE_TAC[INTERP_NATLIT_EXTEND];
   REWRITE_TAC[INTERP_STRLIT_EXTEND]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NATLIT_WF_EXTEND\n%!";;
let NATLIT_WF_EXTEND = prove
 (`!env ci projs.
     Env_find env (ci_name ci) = NONE /\
     natLit_wf env
     ==> natLit_wf (MK_env (CONS ci (env_consts env)) projs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[natLit_wf] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ci0:constant_info`; `ci1:constant_info`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC ENV_FIND_EXTEND_SOME THEN ASM_REWRITE_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STRLIT_WF_EXTEND\n%!";;
let STRLIT_WF_EXTEND = prove
 (`!env ci projs.
     Env_find env (ci_name ci) = NONE /\
     strLit_wf env
     ==> strLit_wf (MK_env (CONS ci (env_consts env)) projs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[strLit_wf] THEN STRIP_TAC THEN CONJ_TAC THENL
  [MATCH_MP_TAC NATLIT_WF_EXTEND THEN ASM_REWRITE_TAC[];
   MAP_EVERY EXISTS_TAC
     [`ciNil:constant_info`; `ciCons:constant_info`; `ciChar:constant_info`;
      `ciOfNat:constant_info`; `ciStr:constant_info`] THEN
   ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
   MATCH_MP_TAC ENV_FIND_EXTEND_SOME THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WELLDENOTED_LIT_EXTEND\n%!";;
let WELLDENOTED_LIT_EXTEND = prove
 (`!l env ci projs.
     Env_find env (ci_name ci) = NONE /\
     WellDenoted_lit env l
     ==> WellDenoted_lit (MK_env (CONS ci (env_consts env)) projs) l`,
  MATCH_MP_TAC literal_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted_lit; NATLIT_WF_EXTEND; STRLIT_WF_EXTEND]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] FIND_PROJ_APPEND\n%!";;
let FIND_PROJ_APPEND = prove
 (`!ps1 ps2 tn i entry.
     find_proj ps1 tn i = SOME entry
     ==> find_proj (APPEND ps1 ps2) tn i = SOME entry`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[find_proj; APPEND; distinctness "option"] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_WELLDENOTED_EXTEND\n%!";;
let INTERP_WELLDENOTED_EXTEND = prove
 (`!e S cval env ci extra_projs val_fn phi rho.
     Env_find env (ci_name ci) = NONE /\
     WellDenoted S cval env e phi rho
     ==> interp S (extend_cval (ci_name ci) val_fn cval)
           (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) e phi rho =
         interp S cval env e phi rho /\
         WellDenoted S (extend_cval (ci_name ci) val_fn cval)
           (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) e phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[WellDenoted; interp];
   REWRITE_TAC[WellDenoted];
   REWRITE_TAC[WellDenoted; interp];
   REWRITE_TAC[WellDenoted] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
      `Env_find (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a0 = SOME ci'`
      ASSUME_TAC THENL
    [MATCH_MP_TAC ENV_FIND_EXTEND_SOME THEN ASM_REWRITE_TAC[];
     SUBGOAL_THEN `~(a0 = ci_name ci)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ENV_FIND_NONE_NE];
      MP_TAC (ISPECL [`S:st_ops`; `extend_cval (ci_name ci) val_fn cval`;
                      `MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)`;
                      `phi:kname->num`; `rho:num->V`; `a0:kname`; `a1:klevel list`; `ci':constant_info`]
                INTERP_ECONST_SOME) THEN
      MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                      `phi:kname->num`; `rho:num->V`; `a0:kname`; `a1:klevel list`; `ci':constant_info`]
                INTERP_ECONST_SOME) THEN
      ASM_SIMP_TAC[EXTEND_CVAL_OTHER]]];
    EXISTS_TAC `ci':constant_info` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ENV_FIND_EXTEND_SOME THEN ASM_REWRITE_TAC[]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   SUBGOAL_THEN
     `interp S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a0 phi rho =
      interp S cval env a0 phi rho /\
      WellDenoted S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a0 phi rho`
     STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
      `interp S (extend_cval (ci_name ci) val_fn cval)
         (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi rho =
       interp S cval env a1 phi rho /\
       WellDenoted S (extend_cval (ci_name ci) val_fn cval)
         (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi rho`
      STRIP_ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     ASM_REWRITE_TAC[]]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   SUBGOAL_THEN
     `interp S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a0 phi rho =
      interp S cval env a0 phi rho /\
      WellDenoted S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a0 phi rho`
     STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [MATCH_MP_TAC ST_LAMV_CONGR THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
     SUBGOAL_THEN
       `interp S (extend_cval (ci_name ci) val_fn cval)
          (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi (vpush x rho) =
        interp S cval env a1 phi (vpush x rho) /\
        WellDenoted S (extend_cval (ci_name ci) val_fn cval)
          (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi (vpush x rho)`
       (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
     FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
     REPEAT STRIP_TAC THEN
     SUBGOAL_THEN
       `interp S (extend_cval (ci_name ci) val_fn cval)
          (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi (vpush x rho) =
        interp S cval env a1 phi (vpush x rho) /\
        WellDenoted S (extend_cval (ci_name ci) val_fn cval)
          (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi (vpush x rho)`
       (fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
     FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   SUBGOAL_THEN
     `interp S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a0 phi rho =
      interp S cval env a0 phi rho /\
      WellDenoted S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a0 phi rho`
     STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [MATCH_MP_TAC ST_PIV_CONGR THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
     SUBGOAL_THEN
       `interp S (extend_cval (ci_name ci) val_fn cval)
          (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi (vpush x rho) =
        interp S cval env a1 phi (vpush x rho) /\
        WellDenoted S (extend_cval (ci_name ci) val_fn cval)
          (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi (vpush x rho)`
       (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
     FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
     REPEAT STRIP_TAC THEN
     SUBGOAL_THEN
       `interp S (extend_cval (ci_name ci) val_fn cval)
          (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi (vpush x rho) =
        interp S cval env a1 phi (vpush x rho) /\
        WellDenoted S (extend_cval (ci_name ci) val_fn cval)
          (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi (vpush x rho)`
       (fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
     FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp] THEN STRIP_TAC THEN
   SUBGOAL_THEN
     `interp S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi rho =
      interp S cval env a1 phi rho /\
      WellDenoted S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a1 phi rho`
     STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
   REWRITE_TAC[WellDenoted; interp] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC INTERP_LIT_EXTEND THEN ASM_MESON_TAC[];
    MATCH_MP_TAC WELLDENOTED_LIT_EXTEND THEN ASM_REWRITE_TAC[]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[WellDenoted; interp; ENV_FINDPROJ; env_tables] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN
     `interp S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a2 phi rho =
      interp S cval env a2 phi rho /\
      WellDenoted S (extend_cval (ci_name ci) val_fn cval)
        (MK_env (CONS ci (env_consts env)) (APPEND (env_tables env) extra_projs)) a2 phi rho`
     STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `entry:proj_entry` THEN
    MATCH_MP_TAC FIND_PROJ_APPEND THEN ASM_REWRITE_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* 4B. Context Satisfaction (`Sat`) and Environment Models (`EnvModel`)      *)
(* ------------------------------------------------------------------------- *)

let SAT_DEF = new_recursive_definition list_RECURSION
  `(!S cval env phi rho. Sat S cval env ([] : kexpr list) phi (rho : num -> V) <=> T) /\
   (!S cval env A Gamma phi rho.
      Sat S cval env (CONS A Gamma) phi rho <=>
      Sat S cval env Gamma phi (shiftE 1 0 rho) /\
      WellDenoted S cval env A phi (shiftE 1 0 rho) /\
      st_IsTy S (interp S cval env A phi (shiftE 1 0 rho)) /\
      st_mem S (rho 0) (interp S cval env A phi (shiftE 1 0 rho)))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SAT_EXT\n%!";;
let SAT_EXT = prove
 (`!Gamma S cval env phi rho1 rho2.
     (!i. rho1 i = rho2 i)
     ==> (Sat S cval env Gamma phi rho1 <=> Sat S cval env Gamma phi rho2)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SAT_DEF] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!i. shiftE 1 0 rho1 i = shiftE 1 0 rho2 i` ASSUME_TAC THENL
  [GEN_TAC THEN REWRITE_TAC[shiftE; LT] THEN ASM_REWRITE_TAC[];
   SUBGOAL_THEN `interp S cval env h phi (shiftE 1 0 rho1) = interp S cval env h phi (shiftE 1 0 rho2)` SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `WellDenoted S cval env h phi (shiftE 1 0 rho1) <=> WellDenoted S cval env h phi (shiftE 1 0 rho2)` SUBST1_TAC THENL
    [MATCH_MP_TAC WELLDENOTED_EXT THEN ASM_REWRITE_TAC[];
     SUBGOAL_THEN `Sat S cval env t phi (shiftE 1 0 rho1) <=> Sat S cval env t phi (shiftE 1 0 rho2)` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SAT_CONS\n%!";;
let SAT_CONS = prove
 (`!S cval env A Gamma phi x rho.
     Sat S cval env (CONS A Gamma) phi (vpush x rho) <=>
     Sat S cval env Gamma phi rho /\
     WellDenoted S cval env A phi rho /\
     st_IsTy S (interp S cval env A phi rho) /\
     st_mem S x (interp S cval env A phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SAT_DEF; vpush] THEN
  SUBGOAL_THEN `interp S cval env A phi (shiftE 1 0 (vpush x rho)) = interp S cval env A phi rho` SUBST1_TAC THENL
  [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_ZERO_PUSH];
   SUBGOAL_THEN `WellDenoted S cval env A phi (shiftE 1 0 (vpush x rho)) <=> WellDenoted S cval env A phi rho` SUBST1_TAC THENL
   [MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[SHIFTE_ZERO_PUSH];
    SUBGOAL_THEN `Sat S cval env Gamma phi (shiftE 1 0 (vpush x rho)) <=> Sat S cval env Gamma phi rho` SUBST1_TAC THENL
    [MATCH_MP_TAC SAT_EXT THEN REWRITE_TAC[SHIFTE_ZERO_PUSH];
     REFL_TAC]]]);;

let ctx_lookup = new_recursive_definition list_RECURSION
  `(!i:num. ctx_lookup ([] : kexpr list) i = (NONE : kexpr option)) /\
   (!A Gamma i. ctx_lookup (CONS A Gamma) i =
      if i = 0 then SOME A else ctx_lookup Gamma (i - 1))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SHIFTE_ADD_1\n%!";;
let SHIFTE_ADD_1 = prove
 (`!n (rho : num -> V) j.
     shiftE n 0 (shiftE 1 0 rho) j = shiftE (SUC n) 0 rho j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[shiftE; LT; ADD_CLAUSES; GSYM ADD1]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SHIFTE_1_AT\n%!";;
let SHIFTE_1_AT = prove
 (`!(rho : num -> V) i. shiftE 1 0 rho i = rho (SUC i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[shiftE; LT; ADD_CLAUSES; GSYM ADD1]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SAT_LOOKUP\n%!";;
let SAT_LOOKUP = prove
 (`!Gamma i A S cval env phi rho.
     Sat S cval env Gamma phi rho /\
     ctx_lookup Gamma i = SOME A
     ==> WellDenoted S cval env A phi (shiftE (SUC i) 0 rho) /\
         st_IsTy S (interp S cval env A phi (shiftE (SUC i) 0 rho)) /\
         st_mem S (rho i) (interp S cval env A phi (shiftE (SUC i) 0 rho))`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[ctx_lookup; distinctness "option"];
   REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[ctx_lookup; SAT_DEF; injectivity "option"; GSYM ONE] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ctx_lookup; NOT_SUC; SUC_SUB1; SAT_DEF] THEN STRIP_TAC THEN
    SUBGOAL_THEN
      `WellDenoted S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho)) /\
       st_IsTy S (interp S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho))) /\
       st_mem S (shiftE 1 0 rho n) (interp S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho)))`
       MP_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     REWRITE_TAC[SHIFTE_1_AT] THEN
     SUBGOAL_THEN
       `interp S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho)) =
        interp S cval env A phi (shiftE (SUC (SUC n)) 0 rho)`
       SUBST1_TAC THENL
     [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_ADD_1];
      SUBGOAL_THEN
        `WellDenoted S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho)) <=>
         WellDenoted S cval env A phi (shiftE (SUC (SUC n)) 0 rho)`
        SUBST1_TAC THENL
      [MATCH_MP_TAC WELLDENOTED_EXT THEN REWRITE_TAC[SHIFTE_ADD_1];
       REWRITE_TAC[]]]]]]);;

(* EnvModel: semantic invariant maintained across declarations *)
let ENVMODEL_PRED = new_definition
  `EnvModel_pred S (env : kenv) (cval : kname -> (kname -> num) -> V) <=>
     (!c psi1 psi2. (!n. psi1 n = psi2 n) ==> cval c psi1 = cval c psi2) /\
     (!c ci. Env_find env c = SOME ci
             ==> !phi rho ls.
                   LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
                   ==> WellDenoted S cval env
                         (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho /\
                       st_IsTy S (interp S cval env
                         (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho) /\
                       st_mem S (interp S cval env (EConst c ls) phi rho)
                         (interp S cval env
                           (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho)) /\
     (!c. MEM c (env_consts env)
          ==> !phi rho.
                WellDenoted S cval env (cv_type (toConstantVal c)) phi rho /\
                st_mem S (cval (ci_name c) phi)
                  (interp S cval env (cv_type (toConstantVal c)) phi rho)) /\
     (!c ci v. Env_find env c = SOME ci /\ const_value ci = SOME v
               ==> !phi rho ls.
                     LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
                     ==> WellDenoted S cval env (instL (cv_lparams (toConstantVal ci)) ls v) phi rho /\
                         cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) =
                           interp S cval env (instL (cv_lparams (toConstantVal ci)) ls v) phi rho) /\
     (!ci psi. Env_find env falseName = SOME ci ==> cval falseName psi = st_empty S) /\
     (!ci psi. Env_find env emptyName = SOME ci ==> cval emptyName psi = st_empty S) /\
     (!ci u phi A a b.
        Env_find env eqName = SOME ci /\
        st_mem S A (st_typeU S (Level_eval phi u)) /\
        st_mem S a A /\
        st_mem S b A
        ==> st_app S (st_app S (st_app S
              (cval eqName (Level_substFn phi (cv_lparams (toConstantVal ci)) [u])) A) a) b =
            st_eqv S a b)`;;

let ENVMODEL_DEF = new_definition
  `EnvModel S (env : kenv) <=> ?cval. EnvModel_pred S env cval`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EM_CONGR\n%!";;
let EM_CONGR = prove
 (`!S env cval c psi1 psi2.
     EnvModel_pred S env cval /\ (!n. psi1 n = psi2 n)
     ==> cval c psi1 = cval c psi2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM FUN_EQ_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EM_TYPE_OK\n%!";;
let EM_TYPE_OK = prove
 (`!S env cval c ci phi rho ls.
     EnvModel_pred S env cval /\
     Env_find env c = SOME ci /\
     LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
     ==> WellDenoted S cval env
           (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho /\
         st_IsTy S (interp S cval env
           (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho) /\
         st_mem S (interp S cval env (EConst c ls) phi rho)
           (interp S cval env
             (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`c:kname`; `ci:constant_info`] o CONJUNCT1 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EM_MEM\n%!";;
let EM_MEM = prove
 (`!S env cval c phi rho.
     EnvModel_pred S env cval /\ MEM c (env_consts env)
     ==> WellDenoted S cval env (cv_type (toConstantVal c)) phi rho /\
         st_mem S (cval (ci_name c) phi)
           (interp S cval env (cv_type (toConstantVal c)) phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPEC `c:constant_info` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)
    ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EM_UNFOLD\n%!";;
let EM_UNFOLD = prove
 (`!S env cval c ci v phi rho ls.
     EnvModel_pred S env cval /\
     Env_find env c = SOME ci /\
     const_value ci = SOME v /\
     LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
     ==> WellDenoted S cval env (instL (cv_lparams (toConstantVal ci)) ls v) phi rho /\
         cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) =
           interp S cval env (instL (cv_lparams (toConstantVal ci)) ls v) phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`c:kname`; `ci:constant_info`; `v:kexpr`] o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EM_FALSE_EMPTY\n%!";;
let EM_FALSE_EMPTY = prove
 (`!S env cval ci psi.
     EnvModel_pred S env cval /\ Env_find env falseName = SOME ci
     ==> cval falseName psi = st_empty S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`ci:constant_info`; `psi:kname->num`] o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EM_EMPTY_EMPTY\n%!";;
let EM_EMPTY_EMPTY = prove
 (`!S env cval ci psi.
     EnvModel_pred S env cval /\ Env_find env emptyName = SOME ci
     ==> cval emptyName psi = st_empty S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`ci:constant_info`; `psi:kname->num`] o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EM_EQ_LAW\n%!";;
let EM_EQ_LAW = prove
 (`!S env cval ci u phi A a b.
     EnvModel_pred S env cval /\
     Env_find env eqName = SOME ci /\
     st_mem S A (st_typeU S (Level_eval phi u)) /\
     st_mem S a A /\
     st_mem S b A
     ==> st_app S (st_app S (st_app S
           (cval eqName (Level_substFn phi (cv_lparams (toConstantVal ci)) [u])) A) a) b =
         st_eqv S a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`ci:constant_info`; `u:klevel`; `phi:kname->num`; `A:V`; `a:V`; `b:V`] o
     CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] VPUSH_2_1_0\n%!";;
let VPUSH_2_1_0 = prove
 (`!b:V a:V A:V rho:num->V.
     vpush b (vpush a (vpush A rho)) 2 = A /\
     vpush b (vpush a (vpush A rho)) 1 = a /\
     vpush b (vpush a (vpush A rho)) 0 = b`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[num_CONV `2`] THEN ONCE_REWRITE_TAC[num_CONV `1`] THEN REWRITE_TAC[vpush]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MODEL_PRED_OF_ENVMODEL_PRED\n%!";;
let MODEL_PRED_OF_ENVMODEL_PRED = prove
 (`!S env cval.
     EnvModel_pred S env cval ==> Model_pred S env cval`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODEL_PRED] THEN REPEAT CONJ_TAC THENL
  [REPEAT STRIP_TAC THEN
   EXISTS_TAC `interp S cval env (cv_type (toConstantVal c)) phi rho` THEN
   MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                   `c:constant_info`; `phi:kname->num`; `rho:num->V`] EM_MEM) THEN
   ASM_SIMP_TAC[DENOTES_OF_WELLDENOTED];
   REPEAT GEN_TAC THEN REWRITE_TAC[DENOTES_CONST_INV] THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC EM_FALSE_EMPTY THEN
   EXISTS_TAC `env:kenv` THEN EXISTS_TAC `ci:constant_info` THEN
   ASM_REWRITE_TAC[];
   REPEAT GEN_TAC THEN
   REWRITE_TAC[DENOTES_APP_INV; DENOTES_CONST_INV; DENOTES_BVAR_INV; VPUSH_2_1_0] THEN
   ASM_MESON_TAC[EM_EQ_LAW]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MODEL_OF_ENVMODEL\n%!";;
let MODEL_OF_ENVMODEL = prove
 (`!S env. EnvModel S env ==> Model S env`,
  REWRITE_TAC[ENVMODEL_DEF; MODEL_DEF] THEN MESON_TAC[MODEL_PRED_OF_ENVMODEL_PRED]);;


(* ------------------------------------------------------------------------- *)
(* 5. Pure Syntactic Kernel Judgments (`Red`, `DefEq`, `DefEqIn`, `Infer`)   *)
(*    and Semantic Soundness (`KERNEL_SOUND`)                                *)
(*    Ported from whitepaper/Fragment/Rules.lean & Sound.lean                *)
(* ------------------------------------------------------------------------- *)

let REDSEM = new_definition
  `RedSem S cval env (Gamma : kexpr list) (e : kexpr) (e' : kexpr) <=>
     !phi rho. Sat S cval env Gamma phi rho /\
               WellDenoted S cval env e phi rho
               ==> WellDenoted S cval env e' phi rho /\
                   interp S cval env e phi rho = interp S cval env e' phi rho`;;

let DEFEQSEM = new_definition
  `DefEqSem S cval env (Gamma : kexpr list) (e1 : kexpr) (e2 : kexpr) <=>
     !phi rho. Sat S cval env Gamma phi rho /\
               WellDenoted S cval env e1 phi rho /\
               WellDenoted S cval env e2 phi rho
               ==> interp S cval env e1 phi rho = interp S cval env e2 phi rho`;;

let DEFEQINSEM = new_definition
  `DefEqInSem S cval env (Gamma : kexpr list) (ty : kexpr) (e1 : kexpr) (e2 : kexpr) <=>
     !phi rho. Sat S cval env Gamma phi rho /\
               WellDenoted S cval env ty phi rho /\
               st_IsTy S (interp S cval env ty phi rho) /\
               WellDenoted S cval env e1 phi rho /\
               WellDenoted S cval env e2 phi rho /\
               st_mem S (interp S cval env e1 phi rho) (interp S cval env ty phi rho) /\
               st_mem S (interp S cval env e2 phi rho) (interp S cval env ty phi rho)
               ==> interp S cval env e1 phi rho = interp S cval env e2 phi rho`;;

let INFERSEM = new_definition
  `InferSem S cval env (Gamma : kexpr list) (e : kexpr) (ty : kexpr) <=>
     !phi rho. Sat S cval env Gamma phi rho
               ==> WellDenoted S cval env e phi rho /\
                   WellDenoted S cval env ty phi rho /\
                   st_IsTy S (interp S cval env ty phi rho) /\
                   st_mem S (interp S cval env e phi rho) (interp S cval env ty phi rho)`;;

(* Per-rule semantic soundness lemmas *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_REFL_SOUND\n%!";;
let RED_REFL_SOUND = prove
 (`!S cval env Gamma e. RedSem S cval env Gamma e e`,
  REWRITE_TAC[REDSEM] THEN SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_TRANS_SOUND\n%!";;
let RED_TRANS_SOUND = prove
 (`!S cval env Gamma e1 e2 e3.
     RedSem S cval env Gamma e1 e2 /\ RedSem S cval env Gamma e2 e3
     ==> RedSem S cval env Gamma e1 e3`,
  REWRITE_TAC[REDSEM] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_APPFN_SOUND\n%!";;
let RED_APPFN_SOUND = prove
 (`!S cval env Gamma f f' a.
     RedSem S cval env Gamma f f'
     ==> RedSem S cval env Gamma (EApp f a) (EApp f' a)`,
  REWRITE_TAC[REDSEM; WellDenoted; interp] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_BETA_SOUND\n%!";;
let RED_BETA_SOUND = prove
 (`!S cval env Gamma A b a ta.
     SetTheory S /\
     InferSem S cval env Gamma a ta /\
     DefEqSem S cval env Gamma ta A
     ==> RedSem S cval env Gamma (EApp (ELam A b) a) (inst0 b a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INFERSEM; DEFEQSEM; REDSEM; WellDenoted; interp] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `WellDenoted S cval env a phi rho /\
     WellDenoted S cval env ta phi rho /\
     st_IsTy S (interp S cval env ta phi rho) /\
     st_mem S (interp S cval env a phi rho) (interp S cval env ta phi rho)`
    STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[];
   SUBGOAL_THEN `interp S cval env ta phi rho = interp S cval env A phi rho` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];
    CONJ_TAC THENL
    [MP_TAC (ISPECL [`b:kexpr`; `a:kexpr`; `S:st_ops`; `cval:kname->(kname->num)->V`;
                     `env:kenv`; `phi:kname->num`; `rho:num->V`] WELLDENOTED_INST0) THEN
     ASM_SIMP_TAC[];
     REWRITE_TAC[INTERP_INST0] THEN
     MATCH_MP_TAC ST_APP_LAMV_ALL THEN ASM_REWRITE_TAC[]]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_ZETA_SOUND\n%!";;
let RED_ZETA_SOUND = prove
 (`!S cval env Gamma ty v b.
     RedSem S cval env Gamma (ELet ty v b) (inst0 b v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REDSEM; WellDenoted; interp; INTERP_INST0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[WELLDENOTED_INST0]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_DELTA_SOUND\n%!";;
let RED_DELTA_SOUND = prove
 (`!S cval env Gamma c ls ci v.
     EnvModel_pred S env cval /\
     Env_find env c = SOME ci /\
     const_value ci = SOME v /\
     LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
     ==> RedSem S cval env Gamma (EConst c ls)
           (instL (cv_lparams (toConstantVal ci)) ls v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REDSEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                  `phi:kname->num`; `rho:num->V`; `c:kname`; `ls:klevel list`; `ci:constant_info`]
            INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                  `c:kname`; `ci:constant_info`; `v:kexpr`;
                  `phi:kname->num`; `rho:num->V`; `ls:klevel list`] EM_UNFOLD) THEN
  ASM_REWRITE_TAC[]);;





let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_APPSPINE_SOUND\n%!";;
let RED_APPSPINE_SOUND = prove
 (`!args S cval env Gamma f f'.
     RedSem S cval env Gamma f f'
     ==> RedSem S cval env Gamma (mkAppN f args) (mkAppN f' args)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC RED_APPFN_SOUND THEN ASM_REWRITE_TAC[]);;





let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_NATLIT_SOUND\n%!";;
let RED_NATLIT_SOUND = prove
 (`!S cval env Gamma n T.
     InferSem S cval env Gamma (natLitToConstructor n) T
     ==> RedSem S cval env Gamma (ELit (LitNat n)) (natLitToConstructor n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INFERSEM; REDSEM; WellDenoted; WellDenoted_lit; interp; interp_lit] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `WellDenoted S cval env (natLitToConstructor n) phi rho` ASSUME_TAC THENL
  [ASM_MESON_TAC[];
   ASM_REWRITE_TAC[] THEN
   MP_TAC (ISPECL [`n:num`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`] DENOTES_NATLIT_OF_WF) THEN
   MP_TAC (ISPECL [`natLitToConstructor n`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`] DENOTES_OF_WELLDENOTED) THEN
   ASM_REWRITE_TAC[] THEN MESON_TAC[DENOTES_FUNCTIONAL]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_STRLIT_SOUND\n%!";;
let RED_STRLIT_SOUND = prove
 (`!S cval env Gamma s T.
     InferSem S cval env Gamma (strLitToConstructor s) T
     ==> RedSem S cval env Gamma (ELit (LitStr s)) (strLitToConstructor s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INFERSEM; REDSEM; WellDenoted; WellDenoted_lit; interp; interp_lit] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `WellDenoted S cval env (strLitToConstructor s) phi rho` ASSUME_TAC THENL
  [ASM_MESON_TAC[];
   ASM_REWRITE_TAC[] THEN
   MP_TAC (ISPECL [`s:num list`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`] DENOTES_STRLIT_OF_WF) THEN
   MP_TAC (ISPECL [`strLitToConstructor s`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`] DENOTES_OF_WELLDENOTED) THEN
   ASM_REWRITE_TAC[] THEN MESON_TAC[DENOTES_FUNCTIONAL]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_REFL_SOUND\n%!";;
let DEFEQ_REFL_SOUND = prove
 (`!S cval env Gamma a. DefEqSem S cval env Gamma a a`,
  REWRITE_TAC[DEFEQSEM] THEN SIMP_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_SYMM_SOUND\n%!";;
let DEFEQ_SYMM_SOUND = prove
 (`!S cval env Gamma a b.
     DefEqSem S cval env Gamma a b ==> DefEqSem S cval env Gamma b a`,
  REWRITE_TAC[DEFEQSEM] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_REDL_SOUND\n%!";;
let DEFEQ_REDL_SOUND = prove
 (`!S cval env Gamma a a' b.
     RedSem S cval env Gamma a a' /\ DefEqSem S cval env Gamma a' b
     ==> DefEqSem S cval env Gamma a b`,
  REWRITE_TAC[REDSEM; DEFEQSEM] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_SORT_SOUND\n%!";;
let DEFEQ_SORT_SOUND = prove
 (`!S cval env Gamma u v.
     Level_isEquiv u v ==> DefEqSem S cval env Gamma (ESort u) (ESort v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[DEFEQSEM; interp] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC LEVEL_ISEQUIV_SOUND THEN ASM_REWRITE_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_CONST_SOUND\n%!";;
let DEFEQ_CONST_SOUND = prove
 (`!S cval env Gamma c us vs.
     Level_isEquivList us vs
     ==> DefEqSem S cval env Gamma (EConst c us) (EConst c vs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[DEFEQSEM; interp] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC LEVEL_SUBSTFN_CONGR THEN ASM_REWRITE_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_APP_SOUND\n%!";;
let DEFEQ_APP_SOUND = prove
 (`!S cval env Gamma f1 a1 f2 a2.
     DefEqSem S cval env Gamma f1 f2 /\ DefEqSem S cval env Gamma a1 a2
     ==> DefEqSem S cval env Gamma (EApp f1 a1) (EApp f2 a2)`,
  REWRITE_TAC[DEFEQSEM; WellDenoted; interp] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MEM_TYPEU_OF\n%!";;
let MEM_TYPEU_OF = prove
 (`!S cval env Gamma A s u phi rho.
     InferSem S cval env Gamma A s /\
     RedSem S cval env Gamma s (ESort u) /\
     Sat S cval env Gamma phi rho
     ==> WellDenoted S cval env A phi rho /\
         st_mem S (interp S cval env A phi rho) (st_typeU S (Level_eval phi u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INFERSEM; REDSEM; interp] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MEM_INTERP_OF\n%!";;
let MEM_INTERP_OF = prove
 (`!S cval env Gamma a ta S0 phi rho.
     InferSem S cval env Gamma a ta /\
     DefEqSem S cval env Gamma ta S0 /\
     Sat S cval env Gamma phi rho /\
     WellDenoted S cval env S0 phi rho
     ==> WellDenoted S cval env a phi rho /\
         st_mem S (interp S cval env a phi rho) (interp S cval env S0 phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INFERSEM; DEFEQSEM] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_APPIN_SOUND\n%!";;
let DEFEQ_APPIN_SOUND = prove
 (`!S cval env Gamma f1 a1 f2 a2 tf S0 B s u ta1 ta2.
     SetTheory S /\
     DefEqSem S cval env Gamma f1 f2 /\
     InferSem S cval env Gamma f1 tf /\
     RedSem S cval env Gamma tf (EForall S0 B) /\
     InferSem S cval env Gamma S0 s /\
     RedSem S cval env Gamma s (ESort u) /\
     InferSem S cval env Gamma a1 ta1 /\
     DefEqSem S cval env Gamma ta1 S0 /\
     InferSem S cval env Gamma a2 ta2 /\
     DefEqSem S cval env Gamma ta2 S0 /\
     DefEqInSem S cval env Gamma S0 a1 a2
     ==> DefEqSem S cval env Gamma (EApp f1 a1) (EApp f2 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[DEFEQSEM; WellDenoted; interp] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  BINOP_TAC THENL
  [UNDISCH_TAC `DefEqSem S cval env Gamma f1 f2` THEN
   REWRITE_TAC[DEFEQSEM] THEN ASM_SIMP_TAC[];
   MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                   `S0:kexpr`; `s:kexpr`; `u:klevel`; `phi:kname->num`; `rho:num->V`]
             MEM_TYPEU_OF) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                   `a1:kexpr`; `ta1:kexpr`; `S0:kexpr`; `phi:kname->num`; `rho:num->V`]
             MEM_INTERP_OF) THEN
   MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                   `a2:kexpr`; `ta2:kexpr`; `S0:kexpr`; `phi:kname->num`; `rho:num->V`]
             MEM_INTERP_OF) THEN
   ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
   UNDISCH_TAC `DefEqInSem S cval env Gamma S0 a1 a2` THEN
   REWRITE_TAC[DEFEQINSEM] THEN DISCH_THEN MATCH_MP_TAC THEN
   ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_PI_SOUND\n%!";;
let DEFEQ_PI_SOUND = prove
 (`!S cval env Gamma A1 B1 A2 B2 s u.
     SetTheory S /\
     DefEqSem S cval env Gamma A1 A2 /\
     InferSem S cval env Gamma A2 s /\
     RedSem S cval env Gamma s (ESort u) /\
     DefEqSem S cval env (CONS A2 Gamma) B1 B2
     ==> DefEqSem S cval env Gamma (EForall A1 B1) (EForall A2 B2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[DEFEQSEM; WellDenoted; interp] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                  `A2:kexpr`; `s:kexpr`; `u:klevel`; `phi:kname->num`; `rho:num->V`]
            MEM_TYPEU_OF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_IsTy S (interp S cval env A2 phi rho)` ASSUME_TAC THENL
  [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU];
   SUBGOAL_THEN `interp S cval env A1 phi rho = interp S cval env A2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `DefEqSem S cval env Gamma A1 A2` THEN
    REWRITE_TAC[DEFEQSEM] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ST_PIV_CONGR THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `DefEqSem S cval env (CONS A2 Gamma) B1 B2` THEN
    REWRITE_TAC[DEFEQSEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SAT_CONS] THEN ASM_MESON_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_LAM_SOUND\n%!";;
let DEFEQ_LAM_SOUND = prove
 (`!S cval env Gamma A1 b1 A2 b2 s u.
     SetTheory S /\
     DefEqSem S cval env Gamma A1 A2 /\
     InferSem S cval env Gamma A2 s /\
     RedSem S cval env Gamma s (ESort u) /\
     DefEqSem S cval env (CONS A2 Gamma) b1 b2
     ==> DefEqSem S cval env Gamma (ELam A1 b1) (ELam A2 b2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[DEFEQSEM; WellDenoted; interp] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                  `A2:kexpr`; `s:kexpr`; `u:klevel`; `phi:kname->num`; `rho:num->V`]
            MEM_TYPEU_OF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_IsTy S (interp S cval env A2 phi rho)` ASSUME_TAC THENL
  [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU];
   SUBGOAL_THEN `interp S cval env A1 phi rho = interp S cval env A2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `DefEqSem S cval env Gamma A1 A2` THEN
    REWRITE_TAC[DEFEQSEM] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `DefEqSem S cval env (CONS A2 Gamma) b1 b2` THEN
    REWRITE_TAC[DEFEQSEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SAT_CONS] THEN ASM_MESON_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_PROOFIRREL_SOUND\n%!";;
let DEFEQ_PROOFIRREL_SOUND = prove
 (`!S cval env Gamma a b ta tb tta u.
     SetTheory S /\
     InferSem S cval env Gamma a ta /\
     InferSem S cval env Gamma b tb /\
     DefEqSem S cval env Gamma ta tb /\
     InferSem S cval env Gamma ta tta /\
     RedSem S cval env Gamma tta (ESort u) /\
     Level_isEquiv u LZero
     ==> DefEqSem S cval env Gamma a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[DEFEQSEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                  `ta:kexpr`; `tta:kexpr`; `u:klevel`; `phi:kname->num`; `rho:num->V`]
            MEM_TYPEU_OF) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPECL [`u:klevel`; `LZero`; `phi:kname->num`] LEVEL_ISEQUIV_SOUND) THEN
  ASM_REWRITE_TAC[LEVEL_EVAL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[st_typeU] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `WellDenoted S cval env ta phi rho /\
     st_mem S (interp S cval env a phi rho) (interp S cval env ta phi rho) /\
     WellDenoted S cval env tb phi rho /\
     st_mem S (interp S cval env b phi rho) (interp S cval env tb phi rho)`
    STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `InferSem S cval env Gamma a ta` THEN
   UNDISCH_TAC `InferSem S cval env Gamma b tb` THEN
   REWRITE_TAC[INFERSEM] THEN ASM_MESON_TAC[];
   SUBGOAL_THEN `interp S cval env ta phi rho = interp S cval env tb phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `DefEqSem S cval env Gamma ta tb` THEN
    REWRITE_TAC[DEFEQSEM] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `st_mem S (interp S cval env ta phi rho) (st_univ S 0)` THEN
    ASM_SIMP_TAC[ST_MEM_UNIV_ZERO] THEN ASM_MESON_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQIN_OF_SOUND\n%!";;
let DEFEQIN_OF_SOUND = prove
 (`!S cval env Gamma T a b.
     DefEqSem S cval env Gamma a b ==> DefEqInSem S cval env Gamma T a b`,
  REWRITE_TAC[DEFEQSEM; DEFEQINSEM] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQIN_SYMM_SOUND\n%!";;
let DEFEQIN_SYMM_SOUND = prove
 (`!S cval env Gamma T a b.
     DefEqInSem S cval env Gamma T a b ==> DefEqInSem S cval env Gamma T b a`,
  REWRITE_TAC[DEFEQINSEM] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_BVAR_SOUND\n%!";;
let INFER_BVAR_SOUND = prove
 (`!S cval env Gamma i A.
     ctx_lookup Gamma i = SOME A
     ==> InferSem S cval env Gamma (EBVar i) (liftN (SUC i) 0 A)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[INFERSEM; WellDenoted; WELLDENOTED_LIFTN; interp; INTERP_LIFTN] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SAT_LOOKUP THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_SORT_SOUND\n%!";;
let INFER_SORT_SOUND = prove
 (`!S cval env Gamma u.
     SetTheory S ==> InferSem S cval env Gamma (ESort u) (ESort (LSucc u))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INFERSEM; WellDenoted; interp; LEVEL_EVAL] THEN
  ASM_SIMP_TAC[ST_ISTY_TYPEU; ST_TYPEU_MEM_TYPEU_SUCC]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_CONST_SOUND\n%!";;
let INFER_CONST_SOUND = prove
 (`!S cval env Gamma c ls ci.
     EnvModel_pred S env cval /\
     Env_find env c = SOME ci /\
     LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
     ==> InferSem S cval env Gamma (EConst c ls)
           (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[INFERSEM; WellDenoted] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
  [EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[];
   MATCH_MP_TAC EM_TYPE_OK THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_APP_SOUND\n%!";;
let INFER_APP_SOUND = prove
 (`!S cval env Gamma f a tf A B t v ta.
     SetTheory S /\
     InferSem S cval env Gamma f tf /\
     RedSem S cval env Gamma tf (EForall A B) /\
     InferSem S cval env (CONS A Gamma) B t /\
     RedSem S cval env (CONS A Gamma) t (ESort v) /\
     InferSem S cval env Gamma a ta /\
     DefEqSem S cval env Gamma ta A
     ==> InferSem S cval env Gamma (EApp f a) (inst0 B a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[INFERSEM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `WellDenoted S cval env f phi rho /\
     WellDenoted S cval env tf phi rho /\
     st_IsTy S (interp S cval env tf phi rho) /\
     st_mem S (interp S cval env f phi rho) (interp S cval env tf phi rho)`
    STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `InferSem S cval env Gamma f tf` THEN REWRITE_TAC[INFERSEM] THEN ASM_MESON_TAC[];
   SUBGOAL_THEN
     `WellDenoted S cval env (EForall A B) phi rho /\
      interp S cval env tf phi rho = interp S cval env (EForall A B) phi rho`
     STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `RedSem S cval env Gamma tf (EForall A B)` THEN REWRITE_TAC[REDSEM] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN
      `WellDenoted S cval env a phi rho /\
       WellDenoted S cval env ta phi rho /\
       st_IsTy S (interp S cval env ta phi rho) /\
       st_mem S (interp S cval env a phi rho) (interp S cval env ta phi rho)`
      STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC `InferSem S cval env Gamma a ta` THEN REWRITE_TAC[INFERSEM] THEN ASM_MESON_TAC[];
     UNDISCH_TAC `WellDenoted S cval env (EForall A B) phi rho` THEN
     REWRITE_TAC[WellDenoted] THEN STRIP_TAC THEN
     SUBGOAL_THEN `interp S cval env ta phi rho = interp S cval env A phi rho` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `DefEqSem S cval env Gamma ta A` THEN REWRITE_TAC[DEFEQSEM] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `Sat S cval env (CONS A Gamma) phi (vpush (interp S cval env a phi rho) rho)` ASSUME_TAC THENL
      [REWRITE_TAC[SAT_CONS] THEN ASM_REWRITE_TAC[];
       MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                       `CONS (A:kexpr) Gamma`; `B:kexpr`; `t:kexpr`; `v:klevel`;
                       `phi:kname->num`; `vpush (interp S cval env a phi rho) rho`]
                 MEM_TYPEU_OF) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       ASM_REWRITE_TAC[WellDenoted; INTERP_INST0; interp] THEN
       CONJ_TAC THENL
       [MP_TAC (ISPECL [`B:kexpr`; `a:kexpr`; `S:st_ops`; `cval:kname->(kname->num)->V`;
                        `env:kenv`; `phi:kname->num`; `rho:num->V`] WELLDENOTED_INST0) THEN
        ASM_SIMP_TAC[];
        CONJ_TAC THENL
        [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU];
         MATCH_MP_TAC ST_APP_MEM_PIV_ALL THEN EXISTS_TAC `interp S cval env A phi rho` THEN
         UNDISCH_TAC `st_mem S (interp S cval env f phi rho) (interp S cval env tf phi rho)` THEN
         ASM_REWRITE_TAC[interp] THEN SIMP_TAC[]]]]]]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_LAM_SOUND\n%!";;
let INFER_LAM_SOUND = prove
 (`!S cval env Gamma A b s bt u.
     SetTheory S /\
     InferSem S cval env Gamma A s /\
     RedSem S cval env Gamma s (ESort u) /\
     InferSem S cval env (CONS A Gamma) b bt
     ==> InferSem S cval env Gamma (ELam A b) (EForall A bt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[INFERSEM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                  `A:kexpr`; `s:kexpr`; `u:klevel`; `phi:kname->num`; `rho:num->V`]
            MEM_TYPEU_OF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_IsTy S (interp S cval env A phi rho)` ASSUME_TAC THENL
  [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU];
   SUBGOAL_THEN
     `!x. st_mem S x (interp S cval env A phi rho)
          ==> WellDenoted S cval env b phi (vpush x rho) /\
              WellDenoted S cval env bt phi (vpush x rho) /\
              st_IsTy S (interp S cval env bt phi (vpush x rho)) /\
              st_mem S (interp S cval env b phi (vpush x rho))
                (interp S cval env bt phi (vpush x rho))`
     ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `InferSem S cval env (CONS A Gamma) b bt` THEN
    REWRITE_TAC[INFERSEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SAT_CONS] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[WellDenoted; interp] THEN REPEAT CONJ_TAC THENL
    [ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[];
     ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[];
     ASM_SIMP_TAC[ST_ISTY_PIV];
     MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[]]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_PI_SOUND\n%!";;
let INFER_PI_SOUND = prove
 (`!S cval env Gamma A B s t u v.
     SetTheory S /\
     InferSem S cval env Gamma A s /\
     RedSem S cval env Gamma s (ESort u) /\
     InferSem S cval env (CONS A Gamma) B t /\
     RedSem S cval env (CONS A Gamma) t (ESort v)
     ==> InferSem S cval env Gamma (EForall A B) (ESort (LIMax u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[INFERSEM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                  `A:kexpr`; `s:kexpr`; `u:klevel`; `phi:kname->num`; `rho:num->V`]
            MEM_TYPEU_OF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_IsTy S (interp S cval env A phi rho)` ASSUME_TAC THENL
  [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU];
   SUBGOAL_THEN
     `!x. st_mem S x (interp S cval env A phi rho)
          ==> WellDenoted S cval env B phi (vpush x rho) /\
              st_mem S (interp S cval env B phi (vpush x rho)) (st_typeU S (Level_eval phi v))`
     ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MEM_TYPEU_OF THEN
    MAP_EVERY EXISTS_TAC [`CONS (A:kexpr) Gamma`; `t:kexpr`] THEN
    ASM_REWRITE_TAC[SAT_CONS];
    REWRITE_TAC[WellDenoted; interp; LEVEL_EVAL] THEN REPEAT CONJ_TAC THENL
    [ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[];
     ASM_SIMP_TAC[ST_ISTY_TYPEU];
     MATCH_MP_TAC ST_PIV_MEM_TYPEU THEN ASM_SIMP_TAC[]]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_LETE_SOUND\n%!";;
let INFER_LETE_SOUND = prove
 (`!S cval env Gamma T v b s tv B u.
     InferSem S cval env Gamma T s /\
     RedSem S cval env Gamma s (ESort u) /\
     InferSem S cval env Gamma v tv /\
     DefEqSem S cval env Gamma tv T /\
     InferSem S cval env Gamma (inst0 b v) B
     ==> InferSem S cval env Gamma (ELet T v b) B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[INFERSEM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `WellDenoted S cval env v phi rho` ASSUME_TAC THENL
  [UNDISCH_TAC `InferSem S cval env Gamma v tv` THEN REWRITE_TAC[INFERSEM] THEN ASM_MESON_TAC[];
   SUBGOAL_THEN
     `WellDenoted S cval env (inst0 b v) phi rho /\
      WellDenoted S cval env B phi rho /\
      st_IsTy S (interp S cval env B phi rho) /\
      st_mem S (interp S cval env (inst0 b v) phi rho) (interp S cval env B phi rho)`
     STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `InferSem S cval env Gamma (inst0 b v) B` THEN REWRITE_TAC[INFERSEM] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `WellDenoted S cval env (inst0 b v) phi rho` THEN
    UNDISCH_TAC `st_mem S (interp S cval env (inst0 b v) phi rho) (interp S cval env B phi rho)` THEN
    ASM_SIMP_TAC[WELLDENOTED_INST0; INTERP_INST0; WellDenoted; interp]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_LITNAT_SOUND\n%!";;
let INFER_LITNAT_SOUND = prove
 (`!S cval env Gamma n ty.
     natLit_wf env /\
     InferSem S cval env Gamma (natLitToConstructor n) ty
     ==> InferSem S cval env Gamma (ELit (LitNat n)) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INFERSEM; WellDenoted; WellDenoted_lit; interp; interp_lit] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `WellDenoted S cval env (natLitToConstructor n) phi rho /\
     WellDenoted S cval env ty phi rho /\
     st_IsTy S (interp S cval env ty phi rho) /\
     st_mem S (interp S cval env (natLitToConstructor n) phi rho) (interp S cval env ty phi rho)`
    STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `InferSem S cval env Gamma (natLitToConstructor n) ty` THEN
   REWRITE_TAC[INFERSEM] THEN ASM_MESON_TAC[];
   SUBGOAL_THEN `interp_natLit S cval phi n = interp S cval env (natLitToConstructor n) phi rho` SUBST1_TAC THENL
   [MP_TAC (ISPECL [`n:num`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`] DENOTES_NATLIT_OF_WF) THEN
    MP_TAC (ISPECL [`natLitToConstructor n`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`] DENOTES_OF_WELLDENOTED) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[DENOTES_FUNCTIONAL];
    ASM_REWRITE_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_LITSTR_SOUND\n%!";;
let INFER_LITSTR_SOUND = prove
 (`!S cval env Gamma s ty.
     strLit_wf env /\
     InferSem S cval env Gamma (strLitToConstructor s) ty
     ==> InferSem S cval env Gamma (ELit (LitStr s)) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INFERSEM; WellDenoted; WellDenoted_lit; interp; interp_lit] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `WellDenoted S cval env (strLitToConstructor s) phi rho /\
     WellDenoted S cval env ty phi rho /\
     st_IsTy S (interp S cval env ty phi rho) /\
     st_mem S (interp S cval env (strLitToConstructor s) phi rho) (interp S cval env ty phi rho)`
    STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `InferSem S cval env Gamma (strLitToConstructor s) ty` THEN
   REWRITE_TAC[INFERSEM] THEN ASM_MESON_TAC[];
   SUBGOAL_THEN `interp_strLit S cval phi s = interp S cval env (strLitToConstructor s) phi rho` SUBST1_TAC THENL
   [MP_TAC (ISPECL [`s:num list`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`] DENOTES_STRLIT_OF_WF) THEN
    MP_TAC (ISPECL [`strLitToConstructor s`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`] DENOTES_OF_WELLDENOTED) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[DENOTES_FUNCTIONAL];
    ASM_REWRITE_TAC[]]]);;

(* Pure syntactic mutual inductive kernel judgments: Red, DefEq, DefEqIn, Infer *)
let KERNEL_RULES, KERNEL_INDUCT, KERNEL_CASES = new_inductive_definition
  `(!env Gamma e. Red env Gamma e e) /\
   (!env Gamma e1 e2 e3.
      Red env Gamma e1 e2 /\ Red env Gamma e2 e3
      ==> Red env Gamma e1 e3) /\
   (!env Gamma f f' a.
      Red env Gamma f f'
      ==> Red env Gamma (EApp f a) (EApp f' a)) /\
   (!env Gamma A b a ta.
      Infer env Gamma a ta /\ DefEq env Gamma ta A
      ==> Red env Gamma (EApp (ELam A b) a) (inst0 b a)) /\
   (!env Gamma ty v b.
      Red env Gamma (ELet ty v b) (inst0 b v)) /\
   (!env Gamma c ls ci v.
      Env_find env c = SOME ci /\
      const_value ci = SOME v /\
      LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
      ==> Red env Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls v)) /\
   (!env Gamma n ty.
      Infer env Gamma (natLitToConstructor n) ty
      ==> Red env Gamma (ELit (LitNat n)) (natLitToConstructor n)) /\
   (!env Gamma s ty.
      Infer env Gamma (strLitToConstructor s) ty
      ==> Red env Gamma (ELit (LitStr s)) (strLitToConstructor s)) /\
   (!env Gamma a. DefEq env Gamma a a) /\
   (!env Gamma a b.
      DefEq env Gamma a b ==> DefEq env Gamma b a) /\
   (!env Gamma a a' b.
      Red env Gamma a a' /\ DefEq env Gamma a' b
      ==> DefEq env Gamma a b) /\
   (!env Gamma u v.
      Level_isEquiv u v ==> DefEq env Gamma (ESort u) (ESort v)) /\
   (!env Gamma c us vs.
      Level_isEquivList us vs ==> DefEq env Gamma (EConst c us) (EConst c vs)) /\
   (!env Gamma f1 a1 f2 a2.
      DefEq env Gamma f1 f2 /\ DefEq env Gamma a1 a2
      ==> DefEq env Gamma (EApp f1 a1) (EApp f2 a2)) /\
   (!env Gamma f1 a1 f2 a2 tf S0 B s u ta1 ta2.
      DefEq env Gamma f1 f2 /\
      Infer env Gamma f1 tf /\
      Red env Gamma tf (EForall S0 B) /\
      Infer env Gamma S0 s /\
      Red env Gamma s (ESort u) /\
      Infer env Gamma a1 ta1 /\
      DefEq env Gamma ta1 S0 /\
      Infer env Gamma a2 ta2 /\
      DefEq env Gamma ta2 S0 /\
      DefEqIn env Gamma S0 a1 a2
      ==> DefEq env Gamma (EApp f1 a1) (EApp f2 a2)) /\
   (!env Gamma A1 B1 A2 B2 s u.
      DefEq env Gamma A1 A2 /\
      Infer env Gamma A2 s /\
      Red env Gamma s (ESort u) /\
      DefEq env (CONS A2 Gamma) B1 B2
      ==> DefEq env Gamma (EForall A1 B1) (EForall A2 B2)) /\
   (!env Gamma A1 b1 A2 b2 s u.
      DefEq env Gamma A1 A2 /\
      Infer env Gamma A2 s /\
      Red env Gamma s (ESort u) /\
      DefEq env (CONS A2 Gamma) b1 b2
      ==> DefEq env Gamma (ELam A1 b1) (ELam A2 b2)) /\
   (!env Gamma A1 b1 A2 b2 s u.
      DefEq env Gamma A1 A2 /\
      Infer env Gamma A2 s /\
      Red env Gamma s (ESort u) /\
      DefEq env (CONS A2 Gamma) b1 b2 /\
      ~(usesVar 0 b1) /\ ~(usesVar 0 b2)
      ==> DefEq env Gamma (ELam A1 b1) (ELam A2 b2)) /\
   (!env Gamma a b ta tb tta u.
      Infer env Gamma a ta /\
      Infer env Gamma b tb /\
      DefEq env Gamma ta tb /\
      Infer env Gamma ta tta /\
      Red env Gamma tta (ESort u) /\
      Level_isEquiv u LZero
      ==> DefEq env Gamma a b) /\
   (!env Gamma ty a b.
      DefEq env Gamma a b ==> DefEqIn env Gamma ty a b) /\
   (!env Gamma ty a b.
      DefEqIn env Gamma ty a b ==> DefEqIn env Gamma ty b a) /\
   (!env Gamma i A.
      ctx_lookup Gamma i = SOME A
      ==> Infer env Gamma (EBVar i) (liftN (SUC i) 0 A)) /\
   (!env Gamma u.
      Infer env Gamma (ESort u) (ESort (LSucc u))) /\
   (!env Gamma c ls ci.
      Env_find env c = SOME ci /\
      LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
      ==> Infer env Gamma (EConst c ls)
            (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)))) /\
   (!env Gamma f a tf A B t v ta.
      Infer env Gamma f tf /\
      Red env Gamma tf (EForall A B) /\
      Infer env (CONS A Gamma) B t /\
      Red env (CONS A Gamma) t (ESort v) /\
      Infer env Gamma a ta /\
      DefEq env Gamma ta A
      ==> Infer env Gamma (EApp f a) (inst0 B a)) /\
   (!env Gamma A b s bt u.
      Infer env Gamma A s /\
      Red env Gamma s (ESort u) /\
      Infer env (CONS A Gamma) b bt
      ==> Infer env Gamma (ELam A b) (EForall A bt)) /\
   (!env Gamma A B s t u v.
      Infer env Gamma A s /\
      Red env Gamma s (ESort u) /\
      Infer env (CONS A Gamma) B t /\
      Red env (CONS A Gamma) t (ESort v)
      ==> Infer env Gamma (EForall A B) (ESort (LIMax u v))) /\
   (!env Gamma ty v b s tv B u.
      Infer env Gamma ty s /\
      Red env Gamma s (ESort u) /\
      Infer env Gamma v tv /\
      DefEq env Gamma tv ty /\
      Infer env Gamma (inst0 b v) B
      ==> Infer env Gamma (ELet ty v b) B) /\
   (!env Gamma n ty.
      natLit_wf env /\
      Infer env Gamma (natLitToConstructor n) ty
      ==> Infer env Gamma (ELit (LitNat n)) ty) /\
   (!env Gamma s ty.
      strLit_wf env /\
      Infer env Gamma (strLitToConstructor s) ty
      ==> Infer env Gamma (ELit (LitStr s)) ty)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] KERNEL_SOUND\n%!";;
let KERNEL_SOUND = prove
 (`(!env Gamma e e'.
      Red env Gamma e e'
      ==> (!S cval. SetTheory S /\ EnvModel_pred S env cval ==> RedSem S cval env Gamma e e')) /\
   (!env Gamma a b.
      DefEq env Gamma a b
      ==> (!S cval. SetTheory S /\ EnvModel_pred S env cval ==> DefEqSem S cval env Gamma a b)) /\
   (!env Gamma ty a b.
      DefEqIn env Gamma ty a b
      ==> (!S cval. SetTheory S /\ EnvModel_pred S env cval ==> DefEqInSem S cval env Gamma ty a b)) /\
   (!env Gamma e ty.
      Infer env Gamma e ty
      ==> (!S cval. SetTheory S /\ EnvModel_pred S env cval ==> InferSem S cval env Gamma e ty))`,
  MATCH_MP_TAC KERNEL_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [(* Red_refl *)
   REWRITE_TAC[RED_REFL_SOUND];
   (* Red_trans *)
   MESON_TAC[RED_TRANS_SOUND];
   (* Red_appFn *)
   MESON_TAC[RED_APPFN_SOUND];
   (* Red_beta *)
   MESON_TAC[RED_BETA_SOUND];
   (* Red_zeta *)
   REWRITE_TAC[RED_ZETA_SOUND];
   (* Red_delta *)
   MESON_TAC[RED_DELTA_SOUND];
   (* Red_natLit *)
   MESON_TAC[RED_NATLIT_SOUND];
   (* Red_strLit *)
   MESON_TAC[RED_STRLIT_SOUND];
   (* DefEq_refl *)
   REWRITE_TAC[DEFEQ_REFL_SOUND];
   (* DefEq_symm *)
   MESON_TAC[DEFEQ_SYMM_SOUND];
   (* DefEq_redL *)
   MESON_TAC[DEFEQ_REDL_SOUND];
   (* DefEq_sort *)
   MESON_TAC[DEFEQ_SORT_SOUND];
   (* DefEq_const *)
   MESON_TAC[DEFEQ_CONST_SOUND];
   (* DefEq_app *)
   MESON_TAC[DEFEQ_APP_SOUND];
   (* DefEq_appIn *)
   MESON_TAC[DEFEQ_APPIN_SOUND];
   (* DefEq_pi *)
   MESON_TAC[DEFEQ_PI_SOUND];
   (* DefEq_lam *)
   MESON_TAC[DEFEQ_LAM_SOUND];
   (* DefEq_lamConst *)
   MESON_TAC[DEFEQ_LAM_SOUND];
   (* DefEq_proofIrrel *)
   MESON_TAC[DEFEQ_PROOFIRREL_SOUND];
   (* DefEqIn_of *)
   MESON_TAC[DEFEQIN_OF_SOUND];
   (* DefEqIn_symm *)
   MESON_TAC[DEFEQIN_SYMM_SOUND];
   (* Infer_bvar *)
   MESON_TAC[INFER_BVAR_SOUND];
   (* Infer_sort *)
   MESON_TAC[INFER_SORT_SOUND];
   (* Infer_const *)
   MESON_TAC[INFER_CONST_SOUND];
   (* Infer_app *)
   MESON_TAC[INFER_APP_SOUND];
   (* Infer_lam *)
   MESON_TAC[INFER_LAM_SOUND];
   (* Infer_pi *)
   MESON_TAC[INFER_PI_SOUND];
   (* Infer_letE *)
   MESON_TAC[INFER_LETE_SOUND];
   (* Infer_litNat *)
   MESON_TAC[INFER_LITNAT_SOUND];
   (* Infer_litStr *)
   MESON_TAC[INFER_LITSTR_SOUND]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_SOUND\n%!";;
let RED_SOUND = prove
 (`!env Gamma e e' S cval.
     Red env Gamma e e' /\ SetTheory S /\ EnvModel_pred S env cval
     ==> RedSem S cval env Gamma e e'`,
  MESON_TAC[CONJUNCT1 KERNEL_SOUND]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_SOUND\n%!";;
let DEFEQ_SOUND = prove
 (`!env Gamma a b S cval.
     DefEq env Gamma a b /\ SetTheory S /\ EnvModel_pred S env cval
     ==> DefEqSem S cval env Gamma a b`,
  MESON_TAC[CONJUNCT1 (CONJUNCT2 KERNEL_SOUND)]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQIN_SOUND\n%!";;
let DEFEQIN_SOUND = prove
 (`!env Gamma ty a b S cval.
     DefEqIn env Gamma ty a b /\ SetTheory S /\ EnvModel_pred S env cval
     ==> DefEqInSem S cval env Gamma ty a b`,
  MESON_TAC[CONJUNCT1 (CONJUNCT2 (CONJUNCT2 KERNEL_SOUND))]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_SOUND\n%!";;
let INFER_SOUND = prove
 (`!env Gamma e ty S cval.
     Infer env Gamma e ty /\ SetTheory S /\ EnvModel_pred S env cval
     ==> InferSem S cval env Gamma e ty`,
  MESON_TAC[CONJUNCT2 (CONJUNCT2 (CONJUNCT2 KERNEL_SOUND))]);;


(* ------------------------------------------------------------------------- *)
(* 5B. Executable Fuel-Bounded Checker (`whnf`, `inferType`, `isDefEq`,      *)
(*     `checkClosedTypeAndVal`) and Soundness (`CHECKER_SOUND`)              *)
(*     Ported from ConLeche/Kernel/Checker.lean & CheckDecl.lean             *)
(* ------------------------------------------------------------------------- *)

let is_some = new_recursive_definition option_RECURSION
  `(is_some (NONE : 'a option) <=> F) /\
   (!x:'a. is_some (SOME x) <=> T)`;;

let dest_some = new_recursive_definition option_RECURSION
  `(!x:'a. dest_some (SOME x) = x)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_SOME_DEST\n%!";;
let IS_SOME_DEST = prove
 (`!x:'a option. is_some x <=> (x = SOME (dest_some x))`,
  GEN_TAC THEN OPTION_CASES_TAC `x:'a option` THEN
  REWRITE_TAC[is_some; dest_some; distinctness "option"]);;

let is_bvar_expr = new_recursive_definition expr_RECURSION
  `(!i. is_bvar_expr (EBVar i) <=> T) /\
   (!idx ty. is_bvar_expr (EFVar idx ty) <=> F) /\
   (!u. is_bvar_expr (ESort u) <=> F) /\
   (!c ls. is_bvar_expr (EConst c ls) <=> F) /\
   (!f a. is_bvar_expr (EApp f a) <=> F) /\
   (!A b. is_bvar_expr (ELam A b) <=> F) /\
   (!A B. is_bvar_expr (EForall A B) <=> F) /\
   (!ty v b. is_bvar_expr (ELet ty v b) <=> F) /\
   (!l. is_bvar_expr (ELit l) <=> F) /\
   (!s i sub. is_bvar_expr (EProj s i sub) <=> F)`;;

let dest_bvar_idx = new_recursive_definition expr_RECURSION
  `(!i. dest_bvar_idx (EBVar i) = i)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_BVAR_EXPR_DEST\n%!";;
let IS_BVAR_EXPR_DEST = prove
 (`!e. is_bvar_expr e <=> (e = EBVar (dest_bvar_idx e))`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[is_bvar_expr; dest_bvar_idx; distinctness "kexpr"]);;

let is_sort_expr = new_recursive_definition expr_RECURSION
  `(!i. is_sort_expr (EBVar i) <=> F) /\
   (!idx ty. is_sort_expr (EFVar idx ty) <=> F) /\
   (!u. is_sort_expr (ESort u) <=> T) /\
   (!c ls. is_sort_expr (EConst c ls) <=> F) /\
   (!f a. is_sort_expr (EApp f a) <=> F) /\
   (!A b. is_sort_expr (ELam A b) <=> F) /\
   (!A B. is_sort_expr (EForall A B) <=> F) /\
   (!ty v b. is_sort_expr (ELet ty v b) <=> F) /\
   (!l. is_sort_expr (ELit l) <=> F) /\
   (!s i sub. is_sort_expr (EProj s i sub) <=> F)`;;

let dest_sort_level = new_recursive_definition expr_RECURSION
  `(!u. dest_sort_level (ESort u) = u)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_SORT_EXPR_DEST\n%!";;
let IS_SORT_EXPR_DEST = prove
 (`!e. is_sort_expr e <=> (e = ESort (dest_sort_level e))`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[is_sort_expr; dest_sort_level; distinctness "kexpr"]);;

let is_const_expr = new_recursive_definition expr_RECURSION
  `(!i. is_const_expr (EBVar i) <=> F) /\
   (!idx ty. is_const_expr (EFVar idx ty) <=> F) /\
   (!u. is_const_expr (ESort u) <=> F) /\
   (!c ls. is_const_expr (EConst c ls) <=> T) /\
   (!f a. is_const_expr (EApp f a) <=> F) /\
   (!A b. is_const_expr (ELam A b) <=> F) /\
   (!A B. is_const_expr (EForall A B) <=> F) /\
   (!ty v b. is_const_expr (ELet ty v b) <=> F) /\
   (!l. is_const_expr (ELit l) <=> F) /\
   (!s i sub. is_const_expr (EProj s i sub) <=> F)`;;

let dest_const_name = new_recursive_definition expr_RECURSION
  `(!c ls. dest_const_name (EConst c ls) = c)`;;

let dest_const_levels = new_recursive_definition expr_RECURSION
  `(!c ls. dest_const_levels (EConst c ls) = ls)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_CONST_EXPR_DEST\n%!";;
let IS_CONST_EXPR_DEST = prove
 (`!e. is_const_expr e <=> (e = EConst (dest_const_name e) (dest_const_levels e))`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[is_const_expr; dest_const_name; dest_const_levels; distinctness "kexpr"]);;

let is_app_expr = new_recursive_definition expr_RECURSION
  `(!i. is_app_expr (EBVar i) <=> F) /\
   (!idx ty. is_app_expr (EFVar idx ty) <=> F) /\
   (!u. is_app_expr (ESort u) <=> F) /\
   (!c ls. is_app_expr (EConst c ls) <=> F) /\
   (!f a. is_app_expr (EApp f a) <=> T) /\
   (!A b. is_app_expr (ELam A b) <=> F) /\
   (!A B. is_app_expr (EForall A B) <=> F) /\
   (!ty v b. is_app_expr (ELet ty v b) <=> F) /\
   (!l. is_app_expr (ELit l) <=> F) /\
   (!s i sub. is_app_expr (EProj s i sub) <=> F)`;;

let dest_app_fn = new_recursive_definition expr_RECURSION
  `(!f a. dest_app_fn (EApp f a) = f)`;;

let dest_app_arg = new_recursive_definition expr_RECURSION
  `(!f a. dest_app_arg (EApp f a) = a)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_APP_EXPR_DEST\n%!";;
let IS_APP_EXPR_DEST = prove
 (`!e. is_app_expr e <=> (e = EApp (dest_app_fn e) (dest_app_arg e))`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[is_app_expr; dest_app_fn; dest_app_arg; distinctness "kexpr"]);;

let is_lam_expr = new_recursive_definition expr_RECURSION
  `(!i. is_lam_expr (EBVar i) <=> F) /\
   (!idx ty. is_lam_expr (EFVar idx ty) <=> F) /\
   (!u. is_lam_expr (ESort u) <=> F) /\
   (!c ls. is_lam_expr (EConst c ls) <=> F) /\
   (!f a. is_lam_expr (EApp f a) <=> F) /\
   (!A b. is_lam_expr (ELam A b) <=> T) /\
   (!A B. is_lam_expr (EForall A B) <=> F) /\
   (!ty v b. is_lam_expr (ELet ty v b) <=> F) /\
   (!l. is_lam_expr (ELit l) <=> F) /\
   (!s i sub. is_lam_expr (EProj s i sub) <=> F)`;;

let dest_lam_dom = new_recursive_definition expr_RECURSION
  `(!A b. dest_lam_dom (ELam A b) = A)`;;

let dest_lam_body = new_recursive_definition expr_RECURSION
  `(!A b. dest_lam_body (ELam A b) = b)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_LAM_EXPR_DEST\n%!";;
let IS_LAM_EXPR_DEST = prove
 (`!e. is_lam_expr e <=> (e = ELam (dest_lam_dom e) (dest_lam_body e))`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[is_lam_expr; dest_lam_dom; dest_lam_body; distinctness "kexpr"]);;

let is_forall_expr = new_recursive_definition expr_RECURSION
  `(!i. is_forall_expr (EBVar i) <=> F) /\
   (!idx ty. is_forall_expr (EFVar idx ty) <=> F) /\
   (!u. is_forall_expr (ESort u) <=> F) /\
   (!c ls. is_forall_expr (EConst c ls) <=> F) /\
   (!f a. is_forall_expr (EApp f a) <=> F) /\
   (!A b. is_forall_expr (ELam A b) <=> F) /\
   (!A B. is_forall_expr (EForall A B) <=> T) /\
   (!ty v b. is_forall_expr (ELet ty v b) <=> F) /\
   (!l. is_forall_expr (ELit l) <=> F) /\
   (!s i sub. is_forall_expr (EProj s i sub) <=> F)`;;

let dest_forall_dom = new_recursive_definition expr_RECURSION
  `(!A B. dest_forall_dom (EForall A B) = A)`;;

let dest_forall_body = new_recursive_definition expr_RECURSION
  `(!A B. dest_forall_body (EForall A B) = B)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_FORALL_EXPR_DEST\n%!";;
let IS_FORALL_EXPR_DEST = prove
 (`!e. is_forall_expr e <=> (e = EForall (dest_forall_dom e) (dest_forall_body e))`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[is_forall_expr; dest_forall_dom; dest_forall_body; distinctness "kexpr"]);;

let hasPis = new_recursive_definition num_RECURSION
  `(!e:kexpr. hasPis 0 e <=> T) /\
   (!k e. hasPis (SUC k) e <=>
      is_forall_expr e /\ hasPis k (dest_forall_body e))`;;

let piResidual = new_recursive_definition num_RECURSION
  `(!e:kexpr. piResidual 0 e = e) /\
   (!k e. piResidual (SUC k) e =
      if is_forall_expr e then piResidual k (dest_forall_body e) else e)`;;

let piDomains = new_recursive_definition num_RECURSION
  `(!e:kexpr. piDomains 0 e = ([] : kexpr list)) /\
   (!k e. piDomains (SUC k) e =
      if is_forall_expr e
      then CONS (dest_forall_dom e) (piDomains k (dest_forall_body e))
      else [])`;;

(* Named projection of the 30 KERNEL_RULES clauses *)
let (RED_REFL, RED_TRANS, RED_APPFN, RED_BETA, RED_ZETA,
     RED_DELTA, RED_NATLIT, RED_STRLIT,
     DEFEQ_REFL, DEFEQ_SYMM, DEFEQ_REDL, DEFEQ_SORT, DEFEQ_CONST,
     DEFEQ_APP, DEFEQ_APPIN, DEFEQ_PI, DEFEQ_LAM, DEFEQ_LAMCONST,
     DEFEQ_PROOFIRREL, DEFEQIN_OF, DEFEQIN_SYMM,
     INFER_BVAR, INFER_SORT, INFER_CONST, INFER_APP,
     INFER_LAM, INFER_PI, INFER_LETE, INFER_LITNAT, INFER_LITSTR) =
  match CONJUNCTS KERNEL_RULES with
  | [c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14; c15; c16; c17; c18; c19; c20; c21; c22; c23; c24; c25; c26; c27; c28; c29; c30] ->
      (c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30)
  | _ -> assert false;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] RED_APPSPINE\n%!";;
let RED_APPSPINE = prove
 (`!args env Gamma f f'.
     Red env Gamma f f' ==> Red env Gamma (mkAppN f args) (mkAppN f' args)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC RED_APPFN THEN ASM_REWRITE_TAC[]);;





let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_REDLR\n%!";;
let DEFEQ_REDLR = prove
 (`!env Gamma a a' b b'.
     Red env Gamma a a' /\ Red env Gamma b b' /\ DefEq env Gamma a' b'
     ==> DefEq env Gamma a b`,
  MESON_TAC[DEFEQ_REDL; DEFEQ_SYMM]);;

(* Executable step functions for whnf, inferType, and isDefEq *)
let whnf_step = new_recursive_definition expr_RECURSION
  `(!w inf def env Gamma i. whnf_step w inf def env Gamma (EBVar i) = EBVar i) /\
   (!w inf def env Gamma idx ty. whnf_step w inf def env Gamma (EFVar idx ty) = EFVar idx ty) /\
   (!w inf def env Gamma u. whnf_step w inf def env Gamma (ESort u) = ESort u) /\
   (!w inf def env Gamma c ls.
      whnf_step w inf def env Gamma (EConst c ls) =
      if is_some (Env_find env c) /\
         is_some (const_value (dest_some (Env_find env c))) /\
         LENGTH ls = LENGTH (cv_lparams (toConstantVal (dest_some (Env_find env c))))
      then w env Gamma
             (instL (cv_lparams (toConstantVal (dest_some (Env_find env c)))) ls
               (dest_some (const_value (dest_some (Env_find env c)))))
      else EConst c ls) /\
   (!w inf def env Gamma f a.
      whnf_step w inf def env Gamma (EApp f a) =
      if is_lam_expr (w env Gamma f) /\
         is_some (inf env Gamma a) /\
         def env Gamma (dest_some (inf env Gamma a)) (dest_lam_dom (w env Gamma f))
      then w env Gamma (inst0 (dest_lam_body (w env Gamma f)) a)
      else EApp (w env Gamma f) a) /\
   (!w inf def env Gamma A b. whnf_step w inf def env Gamma (ELam A b) = ELam A b) /\
   (!w inf def env Gamma A B. whnf_step w inf def env Gamma (EForall A B) = EForall A B) /\
   (!w inf def env Gamma ty v b.
      whnf_step w inf def env Gamma (ELet ty v b) = w env Gamma (inst0 b v)) /\
   (!w inf def env Gamma l. whnf_step w inf def env Gamma (ELit l) = ELit l) /\
   (!w inf def env Gamma s i sub. whnf_step w inf def env Gamma (EProj s i sub) = EProj s i sub)`;;

let checkNatLitWf = new_definition
  `checkNatLitWf (env : kenv) <=>
     is_some (Env_find env natZeroName) /\
     cv_lparams (toConstantVal (dest_some (Env_find env natZeroName))) = [] /\
     is_some (Env_find env natSuccName) /\
     cv_lparams (toConstantVal (dest_some (Env_find env natSuccName))) = []`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SOME_DEST_SOME\n%!";;
let SOME_DEST_SOME = prove
 (`!x:'a option. is_some x ==> x = SOME (dest_some x)`,
  SIMP_TAC[IS_SOME_DEST]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKNATLITWF_SOUND\n%!";;
let CHECKNATLITWF_SOUND = prove
 (`!env. checkNatLitWf env ==> natLit_wf env`,
  GEN_TAC THEN REWRITE_TAC[checkNatLitWf; natLit_wf] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
    [`dest_some (Env_find env natZeroName)`;
     `dest_some (Env_find env natSuccName)`] THEN
  ASM_SIMP_TAC[SOME_DEST_SOME]);;

let checkStrLitWf = new_definition
  `checkStrLitWf (env : kenv) <=>
     checkNatLitWf env /\
     is_some (Env_find env listNilName) /\
     LENGTH (cv_lparams (toConstantVal (dest_some (Env_find env listNilName)))) = 1 /\
     is_some (Env_find env listConsName) /\
     LENGTH (cv_lparams (toConstantVal (dest_some (Env_find env listConsName)))) = 1 /\
     is_some (Env_find env charName) /\
     cv_lparams (toConstantVal (dest_some (Env_find env charName))) = [] /\
     is_some (Env_find env charOfNatName) /\
     cv_lparams (toConstantVal (dest_some (Env_find env charOfNatName))) = [] /\
     is_some (Env_find env stringOfListName) /\
     cv_lparams (toConstantVal (dest_some (Env_find env stringOfListName))) = []`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKSTRLITWF_SOUND\n%!";;
let CHECKSTRLITWF_SOUND = prove
 (`!env. checkStrLitWf env ==> strLit_wf env`,
  GEN_TAC THEN REWRITE_TAC[checkStrLitWf; strLit_wf] THEN STRIP_TAC THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC CHECKNATLITWF_SOUND THEN ASM_REWRITE_TAC[];
   MAP_EVERY EXISTS_TAC
     [`dest_some (Env_find env listNilName)`;
      `dest_some (Env_find env listConsName)`;
      `dest_some (Env_find env charName)`;
      `dest_some (Env_find env charOfNatName)`;
      `dest_some (Env_find env stringOfListName)`] THEN
   ASM_SIMP_TAC[SOME_DEST_SOME]]);;

let infer_lit_step = new_recursive_definition literal_RECURSION
  `(!inf env Gamma n.
      infer_lit_step inf env Gamma (LitNat n) =
      if checkNatLitWf env then inf env Gamma (natLitToConstructor n) else NONE) /\
   (!inf env Gamma s.
      infer_lit_step inf env Gamma (LitStr s) =
      if checkStrLitWf env then inf env Gamma (strLitToConstructor s) else NONE)`;;

let infer_step = new_recursive_definition expr_RECURSION
  `(!w inf def env Gamma i.
      infer_step w inf def env Gamma (EBVar i) =
      if is_some (ctx_lookup Gamma i)
      then SOME (liftN (SUC i) 0 (dest_some (ctx_lookup Gamma i)))
      else NONE) /\
   (!w inf def env Gamma idx ty.
      infer_step w inf def env Gamma (EFVar idx ty) = NONE) /\
   (!w inf def env Gamma u.
      infer_step w inf def env Gamma (ESort u) = SOME (ESort (LSucc u))) /\
   (!w inf def env Gamma c ls.
      infer_step w inf def env Gamma (EConst c ls) =
      if is_some (Env_find env c) /\
         LENGTH ls = LENGTH (cv_lparams (toConstantVal (dest_some (Env_find env c))))
      then SOME (instL (cv_lparams (toConstantVal (dest_some (Env_find env c)))) ls
                   (cv_type (toConstantVal (dest_some (Env_find env c)))))
      else NONE) /\
   (!w inf def env Gamma f a.
      infer_step w inf def env Gamma (EApp f a) =
      if is_some (inf env Gamma f) /\
         is_forall_expr (w env Gamma (dest_some (inf env Gamma f))) /\
         is_some (inf env (CONS (dest_forall_dom (w env Gamma (dest_some (inf env Gamma f)))) Gamma)
                          (dest_forall_body (w env Gamma (dest_some (inf env Gamma f))))) /\
         is_sort_expr (w env (CONS (dest_forall_dom (w env Gamma (dest_some (inf env Gamma f)))) Gamma)
                         (dest_some (inf env (CONS (dest_forall_dom (w env Gamma (dest_some (inf env Gamma f)))) Gamma)
                                             (dest_forall_body (w env Gamma (dest_some (inf env Gamma f))))))) /\
         is_some (inf env Gamma a) /\
         def env Gamma (dest_some (inf env Gamma a))
                       (dest_forall_dom (w env Gamma (dest_some (inf env Gamma f))))
      then SOME (inst0 (dest_forall_body (w env Gamma (dest_some (inf env Gamma f)))) a)
      else NONE) /\
   (!w inf def env Gamma A b.
      infer_step w inf def env Gamma (ELam A b) =
      if is_some (inf env Gamma A) /\
         is_sort_expr (w env Gamma (dest_some (inf env Gamma A))) /\
         is_some (inf env (CONS A Gamma) b)
      then SOME (EForall A (dest_some (inf env (CONS A Gamma) b)))
      else NONE) /\
   (!w inf def env Gamma A B.
      infer_step w inf def env Gamma (EForall A B) =
      if is_some (inf env Gamma A) /\
         is_sort_expr (w env Gamma (dest_some (inf env Gamma A))) /\
         is_some (inf env (CONS A Gamma) B) /\
         is_sort_expr (w env (CONS A Gamma) (dest_some (inf env (CONS A Gamma) B)))
      then SOME (ESort (LIMax (dest_sort_level (w env Gamma (dest_some (inf env Gamma A))))
                              (dest_sort_level (w env (CONS A Gamma) (dest_some (inf env (CONS A Gamma) B))))))
      else NONE) /\
   (!w inf def env Gamma ty v b.
      infer_step w inf def env Gamma (ELet ty v b) =
      if is_some (inf env Gamma ty) /\
         is_sort_expr (w env Gamma (dest_some (inf env Gamma ty))) /\
         is_some (inf env Gamma v) /\
         def env Gamma (dest_some (inf env Gamma v)) ty
      then inf env Gamma (inst0 b v)
      else NONE) /\
   (!w inf def env Gamma l.
      infer_step w inf def env Gamma (ELit l) = infer_lit_step inf env Gamma l) /\
   (!w inf def env Gamma s i sub.
      infer_step w inf def env Gamma (EProj s i sub) = NONE)`;;

let defeq_whnf = new_recursive_definition expr_RECURSION
  `(!w inf def env Gamma i wb.
      defeq_whnf w inf def env Gamma (EBVar i) wb <=>
      is_bvar_expr wb /\ i = dest_bvar_idx wb) /\
   (!w inf def env Gamma idx ty wb.
      defeq_whnf w inf def env Gamma (EFVar idx ty) wb <=> F) /\
   (!w inf def env Gamma u wb.
      defeq_whnf w inf def env Gamma (ESort u) wb <=>
      is_sort_expr wb /\ Level_isEquiv u (dest_sort_level wb)) /\
   (!w inf def env Gamma c ls wb.
      defeq_whnf w inf def env Gamma (EConst c ls) wb <=>
      is_const_expr wb /\ c = dest_const_name wb /\ Level_isEquivList ls (dest_const_levels wb)) /\
   (!w inf def env Gamma f1 a1 wb.
      defeq_whnf w inf def env Gamma (EApp f1 a1) wb <=>
      is_app_expr wb /\
      def env Gamma f1 (dest_app_fn wb) /\
      def env Gamma a1 (dest_app_arg wb)) /\
   (!w inf def env Gamma A1 b1 wb.
      defeq_whnf w inf def env Gamma (ELam A1 b1) wb <=>
      is_lam_expr wb /\
      is_some (inf env Gamma (dest_lam_dom wb)) /\
      is_sort_expr (w env Gamma (dest_some (inf env Gamma (dest_lam_dom wb)))) /\
      def env Gamma A1 (dest_lam_dom wb) /\
      (def env (CONS (dest_lam_dom wb) Gamma) b1 (dest_lam_body wb) \/
       (~(usesVar 0 b1) /\ ~(usesVar 0 (dest_lam_body wb)) /\
        def env (CONS (dest_lam_dom wb) Gamma) b1 (dest_lam_body wb)))) /\
   (!w inf def env Gamma A1 B1 wb.
      defeq_whnf w inf def env Gamma (EForall A1 B1) wb <=>
      is_forall_expr wb /\
      is_some (inf env Gamma (dest_forall_dom wb)) /\
      is_sort_expr (w env Gamma (dest_some (inf env Gamma (dest_forall_dom wb)))) /\
      def env Gamma A1 (dest_forall_dom wb) /\
      def env (CONS (dest_forall_dom wb) Gamma) B1 (dest_forall_body wb)) /\
   (!w inf def env Gamma ty v b wb.
      defeq_whnf w inf def env Gamma (ELet ty v b) wb <=> F) /\
   (!w inf def env Gamma l wb.
      defeq_whnf w inf def env Gamma (ELit l) wb <=> (wb = ELit l)) /\
   (!w inf def env Gamma s i sub wb.
      defeq_whnf w inf def env Gamma (EProj s i sub) wb <=> F)`;;

let defeq_proof_irrel = new_definition
  `defeq_proof_irrel w inf def (env : kenv) (Gamma : kexpr list) (a : kexpr) (b : kexpr) <=>
     is_some (inf env Gamma a) /\
     is_some (inf env Gamma b) /\
     def env Gamma (dest_some (inf env Gamma a)) (dest_some (inf env Gamma b)) /\
     is_some (inf env Gamma (dest_some (inf env Gamma a))) /\
     is_sort_expr (w env Gamma (dest_some (inf env Gamma (dest_some (inf env Gamma a))))) /\
     Level_isEquiv (dest_sort_level (w env Gamma (dest_some (inf env Gamma (dest_some (inf env Gamma a)))))) LZero`;;

let defeq_step = new_definition
  `defeq_step w inf def (env : kenv) (Gamma : kexpr list) (a : kexpr) (b : kexpr) <=>
     defeq_whnf w inf def env Gamma (w env Gamma a) (w env Gamma b) \/
     defeq_proof_irrel w inf def env Gamma a b`;;

let kernel_bundle = new_recursive_definition num_RECURSION
  `(kernel_bundle 0 =
      ((\(env:kenv) (Gamma:kexpr list) (e:kexpr). e),
       (\(env:kenv) (Gamma:kexpr list) (e:kexpr). (NONE : kexpr option)),
       (\(env:kenv) (Gamma:kexpr list) (a:kexpr) (b:kexpr). F))) /\
   (!fuel.
      kernel_bundle (SUC fuel) =
      (whnf_step (FST (kernel_bundle fuel)) (FST (SND (kernel_bundle fuel))) (SND (SND (kernel_bundle fuel))),
       infer_step (FST (kernel_bundle fuel)) (FST (SND (kernel_bundle fuel))) (SND (SND (kernel_bundle fuel))),
       defeq_step (FST (kernel_bundle fuel)) (FST (SND (kernel_bundle fuel))) (SND (SND (kernel_bundle fuel)))))`;;

let whnf = new_definition `whnf fuel = FST (kernel_bundle fuel)`;;
let inferType = new_definition `inferType fuel = FST (SND (kernel_bundle fuel))`;;
let isDefEq = new_definition `isDefEq fuel = SND (SND (kernel_bundle fuel))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WHNF_STEP_SOUND\n%!";;
let WHNF_STEP_SOUND = prove
 (`!e w inf def env Gamma.
     (!env' Gamma' e'. Red env' Gamma' e' (w env' Gamma' e')) /\
     (!env' Gamma' e' ty'. inf env' Gamma' e' = SOME ty' ==> Infer env' Gamma' e' ty') /\
     (!env' Gamma' a' b'. def env' Gamma' a' b' ==> DefEq env' Gamma' a' b')
     ==> Red env Gamma e (whnf_step w inf def env Gamma e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[whnf_step; RED_REFL];
   REWRITE_TAC[whnf_step; RED_REFL];
   REWRITE_TAC[whnf_step; RED_REFL];
   STRIP_TAC THEN REWRITE_TAC[whnf_step] THEN COND_CASES_TAC THEN
   REWRITE_TAC[RED_REFL] THEN
   MATCH_MP_TAC RED_TRANS THEN
   EXISTS_TAC `instL (cv_lparams (toConstantVal (dest_some (Env_find env a0)))) a1
                 (dest_some (const_value (dest_some (Env_find env a0))))` THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RED_DELTA THEN
   ASM_MESON_TAC[IS_SOME_DEST];
   STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   REWRITE_TAC[whnf_step] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC RED_TRANS THEN
    EXISTS_TAC `EApp ((w:kenv->kexpr list->kexpr->kexpr) env Gamma a0) a1` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC RED_APPFN THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC RED_TRANS THEN
     EXISTS_TAC `inst0 (dest_lam_body ((w:kenv->kexpr list->kexpr->kexpr) env Gamma a0)) a1` THEN
     ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[RED_BETA; IS_LAM_EXPR_DEST; IS_SOME_DEST]];
    MATCH_MP_TAC RED_APPFN THEN ASM_REWRITE_TAC[]];
   STRIP_TAC THEN REWRITE_TAC[whnf_step; RED_REFL];
   STRIP_TAC THEN REWRITE_TAC[whnf_step; RED_REFL];
   STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   REWRITE_TAC[whnf_step] THEN MATCH_MP_TAC RED_TRANS THEN
   EXISTS_TAC `inst0 a2 a1` THEN ASM_REWRITE_TAC[RED_ZETA];
   REWRITE_TAC[whnf_step; RED_REFL];
   STRIP_TAC THEN REWRITE_TAC[whnf_step; RED_REFL]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_LIT_STEP_SOUND\n%!";;
let INFER_LIT_STEP_SOUND = prove
 (`!l inf env Gamma ty.
     (!env' Gamma' e' ty'. inf env' Gamma' e' = SOME ty' ==> Infer env' Gamma' e' ty') /\
     infer_lit_step inf env Gamma l = SOME ty
     ==> Infer env Gamma (ELit l) ty`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[infer_lit_step] THEN COND_CASES_TAC THEN
   REWRITE_TAC[distinctness "option"] THEN STRIP_TAC THEN
   MATCH_MP_TAC INFER_LITNAT THEN ASM_MESON_TAC[CHECKNATLITWF_SOUND];
   REWRITE_TAC[infer_lit_step] THEN COND_CASES_TAC THEN
   REWRITE_TAC[distinctness "option"] THEN STRIP_TAC THEN
   MATCH_MP_TAC INFER_LITSTR THEN ASM_MESON_TAC[CHECKSTRLITWF_SOUND]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFER_STEP_SOUND\n%!";;
let INFER_STEP_SOUND = prove
 (`!e w inf def env Gamma ty.
     (!env' Gamma' e'. Red env' Gamma' e' (w env' Gamma' e')) /\
     (!env' Gamma' e' ty'. inf env' Gamma' e' = SOME ty' ==> Infer env' Gamma' e' ty') /\
     (!env' Gamma' a' b'. def env' Gamma' a' b' ==> DefEq env' Gamma' a' b') /\
     infer_step w inf def env Gamma e = SOME ty
     ==> Infer env Gamma e ty`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[infer_step] THEN COND_CASES_TAC THEN
   REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC INFER_BVAR THEN ASM_MESON_TAC[IS_SOME_DEST];
   REWRITE_TAC[infer_step; distinctness "option"];
   REWRITE_TAC[infer_step; injectivity "option"] THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[INFER_SORT];
   REWRITE_TAC[infer_step] THEN COND_CASES_TAC THEN
   REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC INFER_CONST THEN ASM_MESON_TAC[IS_SOME_DEST];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[infer_step] THEN
   COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC INFER_APP THEN
   MAP_EVERY EXISTS_TAC
     [`dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)`;
      `dest_forall_dom ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)))`;
      `dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env
                    (CONS (dest_forall_dom ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)))) Gamma)
                    (dest_forall_body ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)))))`;
      `dest_sort_level ((w:kenv->kexpr list->kexpr->kexpr) env
                         (CONS (dest_forall_dom ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)))) Gamma)
                         (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env
                                       (CONS (dest_forall_dom ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)))) Gamma)
                                       (dest_forall_body ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)))))))`;
      `dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a1)`] THEN
   ASM_MESON_TAC[IS_SOME_DEST; IS_FORALL_EXPR_DEST; IS_SORT_EXPR_DEST];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[infer_step] THEN
   COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC INFER_LAM THEN
   MAP_EVERY EXISTS_TAC
     [`dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)`;
      `dest_sort_level ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)))`] THEN
   ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[infer_step] THEN
   COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC INFER_PI THEN
   MAP_EVERY EXISTS_TAC
     [`dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)`;
      `dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env (CONS a0 Gamma) a1)`] THEN
   ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[infer_step] THEN
   COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
   STRIP_TAC THEN MATCH_MP_TAC INFER_LETE THEN
   MAP_EVERY EXISTS_TAC
     [`dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)`;
      `dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a1)`;
      `dest_sort_level ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a0)))`] THEN
   ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST];
   REWRITE_TAC[infer_step] THEN MESON_TAC[INFER_LIT_STEP_SOUND];
   STRIP_TAC THEN REWRITE_TAC[infer_step; distinctness "option"]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_WHNF_SOUND\n%!";;
let DEFEQ_WHNF_SOUND = prove
 (`!wa w inf def env Gamma wb.
     (!env' Gamma' e'. Red env' Gamma' e' (w env' Gamma' e')) /\
     (!env' Gamma' e' ty'. inf env' Gamma' e' = SOME ty' ==> Infer env' Gamma' e' ty') /\
     (!env' Gamma' a' b'. def env' Gamma' a' b' ==> DefEq env' Gamma' a' b') /\
     defeq_whnf w inf def env Gamma wa wb
     ==> DefEq env Gamma wa wb`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[defeq_whnf] THEN MESON_TAC[IS_BVAR_EXPR_DEST; DEFEQ_REFL];
   REWRITE_TAC[defeq_whnf];
   REWRITE_TAC[defeq_whnf] THEN MESON_TAC[IS_SORT_EXPR_DEST; DEFEQ_SORT];
   REWRITE_TAC[defeq_whnf] THEN MESON_TAC[IS_CONST_EXPR_DEST; DEFEQ_CONST];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[defeq_whnf] THEN
   MESON_TAC[IS_APP_EXPR_DEST; DEFEQ_APP];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[defeq_whnf] THEN
   STRIP_TAC THENL
   [SUBGOAL_THEN `wb = ELam (dest_lam_dom wb) (dest_lam_body wb)` SUBST1_TAC THENL
    [ASM_MESON_TAC[IS_LAM_EXPR_DEST];
     MATCH_MP_TAC DEFEQ_LAM THEN
     MAP_EVERY EXISTS_TAC
       [`dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma (dest_lam_dom wb))`;
        `dest_sort_level ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma (dest_lam_dom wb))))`] THEN
     ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST]];
    SUBGOAL_THEN `wb = ELam (dest_lam_dom wb) (dest_lam_body wb)` SUBST1_TAC THENL
    [ASM_MESON_TAC[IS_LAM_EXPR_DEST];
     MATCH_MP_TAC DEFEQ_LAMCONST THEN
     MAP_EVERY EXISTS_TAC
       [`dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma (dest_lam_dom wb))`;
        `dest_sort_level ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma (dest_lam_dom wb))))`] THEN
     ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST]]];
   STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[defeq_whnf] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN `wb = EForall (dest_forall_dom wb) (dest_forall_body wb)` SUBST1_TAC THENL
   [ASM_MESON_TAC[IS_FORALL_EXPR_DEST];
    MATCH_MP_TAC DEFEQ_PI THEN
    MAP_EVERY EXISTS_TAC
      [`dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma (dest_forall_dom wb))`;
       `dest_sort_level ((w:kenv->kexpr list->kexpr->kexpr) env Gamma (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma (dest_forall_dom wb))))`] THEN
    ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST]];
   STRIP_TAC THEN REWRITE_TAC[defeq_whnf];
   REWRITE_TAC[defeq_whnf] THEN MESON_TAC[DEFEQ_REFL];
   STRIP_TAC THEN REWRITE_TAC[defeq_whnf]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_PROOF_IRREL_SOUND\n%!";;
let DEFEQ_PROOF_IRREL_SOUND = prove
 (`!w inf def env Gamma a b.
     (!env' Gamma' e'. Red env' Gamma' e' (w env' Gamma' e')) /\
     (!env' Gamma' e' ty'. inf env' Gamma' e' = SOME ty' ==> Infer env' Gamma' e' ty') /\
     (!env' Gamma' a' b'. def env' Gamma' a' b' ==> DefEq env' Gamma' a' b') /\
     defeq_proof_irrel w inf def env Gamma a b
     ==> DefEq env Gamma a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[defeq_proof_irrel] THEN STRIP_TAC THEN
  MATCH_MP_TAC DEFEQ_PROOFIRREL THEN
  MAP_EVERY EXISTS_TAC
    [`dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a)`;
     `dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma b)`;
     `dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma
                   (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a)))`;
     `dest_sort_level ((w:kenv->kexpr list->kexpr->kexpr) env Gamma
                        (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma
                                     (dest_some ((inf:kenv->kexpr list->kexpr->kexpr option) env Gamma a)))))`] THEN
  ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DEFEQ_STEP_SOUND\n%!";;
let DEFEQ_STEP_SOUND = prove
 (`!w inf def env Gamma a b.
     (!env' Gamma' e'. Red env' Gamma' e' (w env' Gamma' e')) /\
     (!env' Gamma' e' ty'. inf env' Gamma' e' = SOME ty' ==> Infer env' Gamma' e' ty') /\
     (!env' Gamma' a' b'. def env' Gamma' a' b' ==> DefEq env' Gamma' a' b') /\
     defeq_step w inf def env Gamma a b
     ==> DefEq env Gamma a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[defeq_step] THEN STRIP_TAC THENL
  [MATCH_MP_TAC DEFEQ_REDLR THEN
   MAP_EVERY EXISTS_TAC [`(w:kenv->kexpr list->kexpr->kexpr) env Gamma a`;
                         `(w:kenv->kexpr list->kexpr->kexpr) env Gamma b`] THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DEFEQ_WHNF_SOUND THEN
   MAP_EVERY EXISTS_TAC [`w:kenv->kexpr list->kexpr->kexpr`;
                         `inf:kenv->kexpr list->kexpr->kexpr option`;
                         `def:kenv->kexpr list->kexpr->kexpr->bool`] THEN
   ASM_REWRITE_TAC[];
   MATCH_MP_TAC DEFEQ_PROOF_IRREL_SOUND THEN
   MAP_EVERY EXISTS_TAC [`w:kenv->kexpr list->kexpr->kexpr`;
                         `inf:kenv->kexpr list->kexpr->kexpr option`;
                         `def:kenv->kexpr list->kexpr->kexpr->bool`] THEN
   ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKER_SOUND\n%!";;
let CHECKER_SOUND = prove
 (`!fuel.
     (!env Gamma e. Red env Gamma e (whnf fuel env Gamma e)) /\
     (!env Gamma e ty. inferType fuel env Gamma e = SOME ty ==> Infer env Gamma e ty) /\
     (!env Gamma a b. isDefEq fuel env Gamma a b ==> DefEq env Gamma a b)`,
  INDUCT_TAC THEN REWRITE_TAC[whnf; inferType; isDefEq; kernel_bundle; FST; SND] THENL
  [REWRITE_TAC[RED_REFL; distinctness "option"];
   POP_ASSUM MP_TAC THEN REWRITE_TAC[whnf; inferType; isDefEq] THEN
   STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MATCH_MP_TAC WHNF_STEP_SOUND THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC INFER_STEP_SOUND THEN
    MAP_EVERY EXISTS_TAC
      [`FST (kernel_bundle fuel)`;
       `FST (SND (kernel_bundle fuel))`;
       `SND (SND (kernel_bundle fuel))`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC DEFEQ_STEP_SOUND THEN
    MAP_EVERY EXISTS_TAC
      [`FST (kernel_bundle fuel)`;
       `FST (SND (kernel_bundle fuel))`;
       `SND (SND (kernel_bundle fuel))`] THEN
    ASM_REWRITE_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] WHNF_SOUND\n%!";;
let WHNF_SOUND = prove
 (`!fuel env Gamma e. Red env Gamma e (whnf fuel env Gamma e)`,
  MESON_TAC[CHECKER_SOUND]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INFERTYPE_SOUND\n%!";;
let INFERTYPE_SOUND = prove
 (`!fuel env Gamma e ty.
     inferType fuel env Gamma e = SOME ty ==> Infer env Gamma e ty`,
  MESON_TAC[CHECKER_SOUND]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ISDEFEQ_SOUND\n%!";;
let ISDEFEQ_SOUND = prove
 (`!fuel env Gamma a b.
     isDefEq fuel env Gamma a b ==> DefEq env Gamma a b`,
  MESON_TAC[CHECKER_SOUND]);;

let defaultFuel = new_definition `defaultFuel = 1000`;;

let checkClosedType = new_definition
  `checkClosedType fuel (env : kenv) (ty : kexpr) <=>
     looseBVarsBounded 0 ty /\
     is_some (inferType fuel env [] ty) /\
     is_sort_expr (whnf fuel env [] (dest_some (inferType fuel env [] ty)))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKCLOSEDTYPE_SOUND\n%!";;
let CHECKCLOSEDTYPE_SOUND = prove
 (`!fuel env ty.
     checkClosedType fuel env ty
     ==> looseBVarsBounded 0 ty /\
         (?s u. Infer env [] ty s /\ Red env [] s (ESort u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[checkClosedType] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
    [`dest_some (inferType fuel env [] ty)`;
     `dest_sort_level (whnf fuel env [] (dest_some (inferType fuel env [] ty)))`] THEN
  ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST; WHNF_SOUND; INFERTYPE_SOUND]);;

let checkSortTele = new_definition
  `checkSortTele fuel (env : kenv) (ty : kexpr) <=>
     checkClosedType fuel env ty /\ isSortTele ty`;;

let checkClosedTypeAndVal = new_definition
  `checkClosedTypeAndVal fuel (env : kenv) (ty : kexpr) (v : kexpr) <=>
     looseBVarsBounded 0 ty /\
     looseBVarsBounded 0 v /\
     is_some (inferType fuel env [] ty) /\
     is_sort_expr (whnf fuel env [] (dest_some (inferType fuel env [] ty))) /\
     is_some (inferType fuel env [] v) /\
     isDefEq fuel env [] (dest_some (inferType fuel env [] v)) ty`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKCLOSEDTYPEANDVAL_SOUND\n%!";;
let CHECKCLOSEDTYPEANDVAL_SOUND = prove
 (`!fuel env ty v.
     checkClosedTypeAndVal fuel env ty v
     ==> looseBVarsBounded 0 ty /\
         looseBVarsBounded 0 v /\
         (?s tv u.
            Infer env [] ty s /\
            Red env [] s (ESort u) /\
            Infer env [] v tv /\
            DefEq env [] tv ty)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[checkClosedTypeAndVal] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
    [`dest_some (inferType fuel env [] ty)`;
     `dest_some (inferType fuel env [] v)`;
     `dest_sort_level (whnf fuel env [] (dest_some (inferType fuel env [] ty)))`] THEN
  ASM_MESON_TAC[IS_SOME_DEST; IS_SORT_EXPR_DEST; WHNF_SOUND; INFERTYPE_SOUND; ISDEFEQ_SOUND]);;


(* ------------------------------------------------------------------------- *)
(* 6. Pinned Basis Constants, Constructive EnvModel Extensions, Pure         *)
(*    Syntactic `checkDecl`, and Two-Phase Cached `checkDecls`               *)
(*    Ported from ConLeche/Kernel/CheckDecl.lean, Model/Fold.lean,           *)
(*    Model/Capstone.lean, Cached/Installed.lean                             *)
(* ------------------------------------------------------------------------- *)

let kernel_error_INDUCT, kernel_error_RECURSION = define_type
  "kernel_error = ErrAlreadyDeclared kname
                | ErrReservedName kname
                | ErrTypeMismatch kname
                | ErrNotAType kname
                | ErrIllFormedDecl kname
                | ErrUnsupported
                | ErrParseError";;

let falseCI = new_definition
  `falseCI = CIIndAll (MK_constant_val falseName [] (ESort LZero))
    (MK_ind_caps F NAnon 0 0 F 0 F (SOME []) [falseName] 0 [])`;;

let emptyCI = new_definition
  `emptyCI = CIIndAll (MK_constant_val emptyName [] (ESort (LSucc LZero)))
    (MK_ind_caps F NAnon 0 0 F 0 F NONE [emptyName] 0 [])`;;

let eqType = new_definition
  `eqType = EForall (ESort (LParam uParamName))
              (EForall (EBVar 0)
                (EForall (EBVar 1) (ESort LZero)))`;;

let eqCI = new_definition
  `eqCI = CIIndAll (MK_constant_val eqName [uParamName] eqType)
    (MK_ind_caps F NAnon 0 0 F 0 T (SOME []) [eqName] 2 [eqReflName])`;;

let natCI = new_definition
  `natCI = CIIndAll (MK_constant_val natName [] (ESort (LSucc LZero)))
    (MK_ind_caps F NAnon 0 0 F 0 F NONE [natName] 0 [natZeroName;natSuccName])`;;

let quotCI = new_definition
  `quotCI = CIIndAll (MK_constant_val quotName [uParamName]
    (EForall (ESort (LParam uParamName))
      (EForall (EForall (EBVar 0) (EForall (EBVar 1) (ESort LZero))) (ESort (LParam uParamName)))))
    (MK_ind_caps F NAnon 0 0 F 0 F (SOME [uParamName]) [] 0 [])`;;

let isReservedBasisName = new_definition
  `isReservedBasisName n <=> (n = falseName \/ n = emptyName \/ n = eqName)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ISRESERVEDBASISNAME_FALSE\n%!";;
let ISRESERVEDBASISNAME_FALSE = prove
 (`!n. ~(isReservedBasisName n) <=>
       ~(n = falseName) /\ ~(n = emptyName) /\ ~(n = eqName)`,
  REWRITE_TAC[isReservedBasisName; DE_MORGAN_THM]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] FALSE_EMPTY_EQ_DISTINCT\n%!";;
let FALSE_EMPTY_EQ_DISTINCT = prove
 (`~(falseName = emptyName) /\
   ~(emptyName = falseName) /\
   ~(falseName = eqName) /\
   ~(eqName = falseName) /\
   ~(emptyName = eqName) /\
   ~(eqName = emptyName) /\
   ~(natName = falseName) /\
   ~(natName = emptyName) /\
   ~(natName = eqName) /\
   ~(quotName = falseName) /\
   ~(quotName = emptyName) /\
   ~(quotName = eqName)`,
  REWRITE_TAC[falseName; emptyName; eqName; natName; quotName;
              injectivity "kname"; injectivity "list"; distinctness "list"; ARITH_EQ]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NOT_ISRESERVED_NAT_QUOT\n%!";;
let NOT_ISRESERVED_NAT_QUOT = prove
 (`~(isReservedBasisName natName) /\ ~(isReservedBasisName quotName)`,
  REWRITE_TAC[ISRESERVEDBASISNAME_FALSE; FALSE_EMPTY_EQ_DISTINCT]);;

(* Empty environment model *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ENVMODEL_EMPTY\n%!";;
let ENVMODEL_EMPTY = prove
 (`!S. SetTheory S ==> EnvModel S Env_empty`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENVMODEL_DEF] THEN
  EXISTS_TAC `(\(c:kname) (psi:kname->num). st_empty S)` THEN
  REWRITE_TAC[ENVMODEL_PRED; ENV_EMPTY; env_consts; ENV_FIND; find_const;
              MEM; distinctness "option"]);;

(* Helper lemmas for extending EnvModel with a fresh constant *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INTERP_WELLDENOTED_EXTEND_CONST\n%!";;
let INTERP_WELLDENOTED_EXTEND_CONST = prove
 (`!S cval env ci val_fn phi e rho.
     Env_find env (ci_name ci) = NONE /\
     WellDenoted S cval env e phi rho
     ==> interp S (extend_cval (ci_name ci) val_fn cval)
           (MK_env (CONS ci (env_consts env)) (env_tables env)) e phi rho =
         interp S cval env e phi rho /\
         WellDenoted S (extend_cval (ci_name ci) val_fn cval)
           (MK_env (CONS ci (env_consts env)) (env_tables env)) e phi rho`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPECL [`e:kexpr`; `S:st_ops`; `cval:kname->(kname->num)->V`;
                  `env:kenv`; `ci:constant_info`; `[]:proj_entry list`;
                  `val_fn:(kname->num)->V`; `phi:kname->num`; `rho:num->V`]
            INTERP_WELLDENOTED_EXTEND) THEN
  REWRITE_TAC[APPEND_NIL]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ENV_FIND_PREPEND_INV\n%!";;
let ENV_FIND_PREPEND_INV = prove
 (`!env ci ci_c c.
     Env_find (MK_env (CONS ci (env_consts env)) (env_tables env)) c = SOME ci_c
     ==> (c = ci_name ci /\ ci_c = ci) \/
         (~(c = ci_name ci) /\ Env_find env c = SOME ci_c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENV_FIND; env_consts; find_const] THEN
  COND_CASES_TAC THEN REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] FIND_CONST_NONE_MEM_NE\n%!";;
let FIND_CONST_NONE_MEM_NE = prove
 (`!cs nm c.
     find_const cs nm = NONE /\ MEM c cs
     ==> ~(ci_name c = nm)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[find_const; MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
  ASM_MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ENV_FIND_NONE_MEM_NE\n%!";;
let ENV_FIND_NONE_MEM_NE = prove
 (`!env nm c.
     Env_find env nm = NONE /\ MEM c (env_consts env)
     ==> ~(ci_name c = nm)`,
  REWRITE_TAC[ENV_FIND; FIND_CONST_NONE_MEM_NE]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EXTEND_ENVMODEL_GENERAL\n%!";;
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EXTEND_ENVMODEL_PRED\n%!";;
let EXTEND_ENVMODEL_PRED = prove
 (`!S env ci val0 cval.
     SetTheory S /\
     EnvModel_pred S env cval /\
     Env_find env (ci_name ci) = NONE /\
     ((!phi rho.
                    WellDenoted S cval env (cv_type (toConstantVal ci)) phi rho /\
                    st_IsTy S (interp S cval env (cv_type (toConstantVal ci)) phi rho) /\
                    st_mem S (val0 cval phi) (interp S cval env (cv_type (toConstantVal ci)) phi rho)) /\
                 (!v phi rho.
                    const_value ci = SOME v
                    ==> WellDenoted S cval env v phi rho /\
                        val0 cval phi = interp S cval env v phi rho) /\
                 (ci_name ci = falseName ==> !psi. val0 cval psi = st_empty S) /\
                 (ci_name ci = emptyName ==> !psi. val0 cval psi = st_empty S) /\
                 (ci_name ci = eqName
                  ==> !u phi A a b.
                        st_mem S A (st_typeU S (Level_eval phi u)) /\
                        st_mem S a A /\
                        st_mem S b A
                        ==> st_app S (st_app S (st_app S
                              (val0 cval (Level_substFn phi (cv_lparams (toConstantVal ci)) [u])) A) a) b =
                            st_eqv S a b))
     ==> EnvModel_pred S (MK_env (CONS ci (env_consts env)) (env_tables env))
           (extend_cval (ci_name ci) (val0 cval) cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ENVMODEL_PRED] THEN REPEAT CONJ_TAC THENL
  [(* 1. cval congruence *)
   REWRITE_TAC[GSYM FUN_EQ_THM] THEN SIMP_TAC[];
   (* 2. em_type_ok *)
   REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`;
                   `extend_cval (ci_name ci) ((val0:(kname->(kname->num)->V)->(kname->num)->V) cval) cval`;
                   `MK_env (CONS ci (env_consts env)) (env_tables env)`;
                   `phi:kname->num`; `rho:num->V`; `c:kname`; `ls:klevel list`; `ci':constant_info`]
             INTERP_ECONST_SOME) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `c:kname`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [(* New constant ci *)
    ASM_REWRITE_TAC[EXTEND_CVAL_SAME; WELLDENOTED_INSTL; INTERP_INSTL] THEN
    SUBGOAL_THEN
      `WellDenoted S cval env (cv_type (toConstantVal ci))
         (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho /\
       st_IsTy S (interp S cval env (cv_type (toConstantVal ci))
         (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho) /\
       st_mem S (val0 cval (Level_substFn phi (cv_lparams (toConstantVal ci)) ls))
         (interp S cval env (cv_type (toConstantVal ci))
           (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho)`
      STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                     `Level_substFn phi (cv_lparams (toConstantVal ci)) ls`;
                     `cv_type (toConstantVal ci)`; `rho:num->V`]
               INTERP_WELLDENOTED_EXTEND_CONST) THEN
     ASM_SIMP_TAC[]];
    (* Old constant in env *)
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN
    MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                    `c:kname`; `ci':constant_info`; `phi:kname->num`; `rho:num->V`; `ls:klevel list`]
              EM_TYPE_OK) THEN
    MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`; `c:kname`; `ls:klevel list`; `ci':constant_info`]
              INTERP_ECONST_SOME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                    `phi:kname->num`;
                    `instL (cv_lparams (toConstantVal ci')) ls (cv_type (toConstantVal ci'))`;
                    `rho:num->V`]
              INTERP_WELLDENOTED_EXTEND_CONST) THEN
    ASM_SIMP_TAC[]];
   (* 3. em_mem *)
   GEN_TAC THEN REWRITE_TAC[env_consts; MEM] THEN STRIP_TAC THEN REPEAT GEN_TAC THENL
   [(* New constant ci *)
    ASM_REWRITE_TAC[EXTEND_CVAL_SAME] THEN
    SUBGOAL_THEN
      `WellDenoted S cval env (cv_type (toConstantVal ci)) phi rho /\
       st_IsTy S (interp S cval env (cv_type (toConstantVal ci)) phi rho) /\
       st_mem S (val0 cval phi) (interp S cval env (cv_type (toConstantVal ci)) phi rho)`
      STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                     `phi:kname->num`; `cv_type (toConstantVal ci)`; `rho:num->V`]
               INTERP_WELLDENOTED_EXTEND_CONST) THEN
     ASM_SIMP_TAC[]];
    (* Old constant in env *)
    SUBGOAL_THEN `~(ci_name c = ci_name ci)` ASSUME_TAC THENL
    [ASM_MESON_TAC[ENV_FIND_NONE_MEM_NE];
     ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN
     MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                     `c:constant_info`; `phi:kname->num`; `rho:num->V`] EM_MEM) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                     `phi:kname->num`; `cv_type (toConstantVal c)`; `rho:num->V`]
               INTERP_WELLDENOTED_EXTEND_CONST) THEN
     ASM_SIMP_TAC[]]];
   (* 4. em_unfold *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `c:kname`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [(* New constant ci *)
    UNDISCH_TAC `const_value ci' = SOME v` THEN
    ASM_REWRITE_TAC[EXTEND_CVAL_SAME; WELLDENOTED_INSTL; INTERP_INSTL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `WellDenoted S cval env v (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho /\
       val0 cval (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) =
         interp S cval env v (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho`
      STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                     `Level_substFn phi (cv_lparams (toConstantVal ci)) ls`;
                     `v:kexpr`; `rho:num->V`]
               INTERP_WELLDENOTED_EXTEND_CONST) THEN
     ASM_SIMP_TAC[]];
    (* Old constant in env *)
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN
    MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                    `c:kname`; `ci':constant_info`; `v:kexpr`;
                    `phi:kname->num`; `rho:num->V`; `ls:klevel list`] EM_UNFOLD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                    `phi:kname->num`;
                    `instL (cv_lparams (toConstantVal ci')) ls v`;
                    `rho:num->V`]
              INTERP_WELLDENOTED_EXTEND_CONST) THEN
    ASM_SIMP_TAC[]];
   (* 5. em_false_empty *)
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `falseName`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[EXTEND_CVAL_SAME];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN MATCH_MP_TAC EM_FALSE_EMPTY THEN
    MAP_EVERY EXISTS_TAC [`env:kenv`; `ci':constant_info`] THEN ASM_REWRITE_TAC[]];
   (* 6. em_empty_empty *)
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `emptyName`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[EXTEND_CVAL_SAME];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN MATCH_MP_TAC EM_EMPTY_EMPTY THEN
    MAP_EVERY EXISTS_TAC [`env:kenv`; `ci':constant_info`] THEN ASM_REWRITE_TAC[]];
   (* 7. em_eq_law *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `eqName`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[EXTEND_CVAL_SAME];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN MATCH_MP_TAC EM_EQ_LAW THEN
    EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]]]);;

let EXTEND_ENVMODEL_GENERAL = prove
 (`!S env ci val0.
     SetTheory S /\
     EnvModel S env /\
     Env_find env (ci_name ci) = NONE /\
     (!cval. EnvModel_pred S env cval
             ==> (!phi rho.
                    WellDenoted S cval env (cv_type (toConstantVal ci)) phi rho /\
                    st_IsTy S (interp S cval env (cv_type (toConstantVal ci)) phi rho) /\
                    st_mem S (val0 cval phi) (interp S cval env (cv_type (toConstantVal ci)) phi rho)) /\
                 (!v phi rho.
                    const_value ci = SOME v
                    ==> WellDenoted S cval env v phi rho /\
                        val0 cval phi = interp S cval env v phi rho) /\
                 (ci_name ci = falseName ==> !psi. val0 cval psi = st_empty S) /\
                 (ci_name ci = emptyName ==> !psi. val0 cval psi = st_empty S) /\
                 (ci_name ci = eqName
                  ==> !u phi A a b.
                        st_mem S A (st_typeU S (Level_eval phi u)) /\
                        st_mem S a A /\
                        st_mem S b A
                        ==> st_app S (st_app S (st_app S
                              (val0 cval (Level_substFn phi (cv_lparams (toConstantVal ci)) [u])) A) a) b =
                            st_eqv S a b))
     ==> EnvModel S (MK_env (CONS ci (env_consts env)) (env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_DEF] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `cval:kname->(kname->num)->V`)
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN (MP_TAC o SPEC `cval:kname->(kname->num)->V`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `extend_cval (ci_name ci) ((val0:(kname->(kname->num)->V)->(kname->num)->V) cval) cval` THEN
  REWRITE_TAC[ENVMODEL_PRED] THEN REPEAT CONJ_TAC THENL
  [(* 1. cval congruence *)
   REWRITE_TAC[GSYM FUN_EQ_THM] THEN SIMP_TAC[];
   (* 2. em_type_ok *)
   REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`;
                   `extend_cval (ci_name ci) ((val0:(kname->(kname->num)->V)->(kname->num)->V) cval) cval`;
                   `MK_env (CONS ci (env_consts env)) (env_tables env)`;
                   `phi:kname->num`; `rho:num->V`; `c:kname`; `ls:klevel list`; `ci':constant_info`]
             INTERP_ECONST_SOME) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `c:kname`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [(* New constant ci *)
    ASM_REWRITE_TAC[EXTEND_CVAL_SAME; WELLDENOTED_INSTL; INTERP_INSTL] THEN
    SUBGOAL_THEN
      `WellDenoted S cval env (cv_type (toConstantVal ci))
         (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho /\
       st_IsTy S (interp S cval env (cv_type (toConstantVal ci))
         (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho) /\
       st_mem S (val0 cval (Level_substFn phi (cv_lparams (toConstantVal ci)) ls))
         (interp S cval env (cv_type (toConstantVal ci))
           (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho)`
      STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                     `Level_substFn phi (cv_lparams (toConstantVal ci)) ls`;
                     `cv_type (toConstantVal ci)`; `rho:num->V`]
               INTERP_WELLDENOTED_EXTEND_CONST) THEN
     ASM_SIMP_TAC[]];
    (* Old constant in env *)
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN
    MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                    `c:kname`; `ci':constant_info`; `phi:kname->num`; `rho:num->V`; `ls:klevel list`]
              EM_TYPE_OK) THEN
    MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`; `c:kname`; `ls:klevel list`; `ci':constant_info`]
              INTERP_ECONST_SOME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                    `phi:kname->num`;
                    `instL (cv_lparams (toConstantVal ci')) ls (cv_type (toConstantVal ci'))`;
                    `rho:num->V`]
              INTERP_WELLDENOTED_EXTEND_CONST) THEN
    ASM_SIMP_TAC[]];
   (* 3. em_mem *)
   GEN_TAC THEN REWRITE_TAC[env_consts; MEM] THEN STRIP_TAC THEN REPEAT GEN_TAC THENL
   [(* New constant ci *)
    ASM_REWRITE_TAC[EXTEND_CVAL_SAME] THEN
    SUBGOAL_THEN
      `WellDenoted S cval env (cv_type (toConstantVal ci)) phi rho /\
       st_IsTy S (interp S cval env (cv_type (toConstantVal ci)) phi rho) /\
       st_mem S (val0 cval phi) (interp S cval env (cv_type (toConstantVal ci)) phi rho)`
      STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                     `phi:kname->num`; `cv_type (toConstantVal ci)`; `rho:num->V`]
               INTERP_WELLDENOTED_EXTEND_CONST) THEN
     ASM_SIMP_TAC[]];
    (* Old constant in env *)
    SUBGOAL_THEN `~(ci_name c = ci_name ci)` ASSUME_TAC THENL
    [ASM_MESON_TAC[ENV_FIND_NONE_MEM_NE];
     ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN
     MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                     `c:constant_info`; `phi:kname->num`; `rho:num->V`] EM_MEM) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                     `phi:kname->num`; `cv_type (toConstantVal c)`; `rho:num->V`]
               INTERP_WELLDENOTED_EXTEND_CONST) THEN
     ASM_SIMP_TAC[]]];
   (* 4. em_unfold *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `c:kname`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [(* New constant ci *)
    UNDISCH_TAC `const_value ci' = SOME v` THEN
    ASM_REWRITE_TAC[EXTEND_CVAL_SAME; WELLDENOTED_INSTL; INTERP_INSTL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `WellDenoted S cval env v (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho /\
       val0 cval (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) =
         interp S cval env v (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) rho`
      STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                     `Level_substFn phi (cv_lparams (toConstantVal ci)) ls`;
                     `v:kexpr`; `rho:num->V`]
               INTERP_WELLDENOTED_EXTEND_CONST) THEN
     ASM_SIMP_TAC[]];
    (* Old constant in env *)
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN
    MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                    `c:kname`; `ci':constant_info`; `v:kexpr`;
                    `phi:kname->num`; `rho:num->V`; `ls:klevel list`] EM_UNFOLD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `ci:constant_info`; `(val0:(kname->(kname->num)->V)->(kname->num)->V) cval`;
                    `phi:kname->num`;
                    `instL (cv_lparams (toConstantVal ci')) ls v`;
                    `rho:num->V`]
              INTERP_WELLDENOTED_EXTEND_CONST) THEN
    ASM_SIMP_TAC[]];
   (* 5. em_false_empty *)
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `falseName`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[EXTEND_CVAL_SAME];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN MATCH_MP_TAC EM_FALSE_EMPTY THEN
    MAP_EVERY EXISTS_TAC [`env:kenv`; `ci':constant_info`] THEN ASM_REWRITE_TAC[]];
   (* 6. em_empty_empty *)
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `emptyName`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[EXTEND_CVAL_SAME];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN MATCH_MP_TAC EM_EMPTY_EMPTY THEN
    MAP_EVERY EXISTS_TAC [`env:kenv`; `ci':constant_info`] THEN ASM_REWRITE_TAC[]];
   (* 7. em_eq_law *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC (ISPECL [`env:kenv`; `ci:constant_info`; `ci':constant_info`; `eqName`]
             ENV_FIND_PREPEND_INV) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[EXTEND_CVAL_SAME];
    ASM_SIMP_TAC[EXTEND_CVAL_OTHER] THEN MATCH_MP_TAC EM_EQ_LAW THEN
    EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]]]);;


(* Extending EnvModel with a syntactically checked theorem/definition/opaque/recursor *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EXTEND_ENVMODEL_CHECKED\n%!";;
let EXTEND_ENVMODEL_CHECKED = prove
 (`!S fuel env ci val.
     SetTheory S /\
     EnvModel S env /\
     ~(isReservedBasisName (ci_name ci)) /\
     Env_find env (ci_name ci) = NONE /\
     checkClosedTypeAndVal fuel env (cv_type (toConstantVal ci)) val /\
     (const_value ci = NONE \/ const_value ci = SOME val)
     ==> EnvModel S (MK_env (CONS ci (env_consts env)) (env_tables env))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ISRESERVEDBASISNAME_FALSE] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC (ISPECL [`fuel:num`; `env:kenv`; `cv_type (toConstantVal ci)`; `val:kexpr`]
            CHECKCLOSEDTYPEANDVAL_SOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTEND_ENVMODEL_GENERAL THEN
  EXISTS_TAC `\cval (psi:kname->num). interp S cval env val psi (\i:num. st_empty S)` THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `!phi rho.
       WellDenoted S cval env (cv_type (toConstantVal ci)) phi rho /\
       WellDenoted S cval env s phi rho /\
       st_IsTy S (interp S cval env s phi rho) /\
       st_mem S (interp S cval env (cv_type (toConstantVal ci)) phi rho)
         (interp S cval env s phi rho)`
    ASSUME_TAC THENL
  [MP_TAC (ISPECL [`env:kenv`; `[]:kexpr list`; `cv_type (toConstantVal ci)`;
                   `s:kexpr`; `S:st_ops`; `cval:kname->(kname->num)->V`]
             INFER_SOUND) THEN
   ASM_REWRITE_TAC[INFERSEM; SAT_DEF];
   SUBGOAL_THEN
     `!phi rho.
        interp S cval env s phi rho = st_typeU S (Level_eval phi u)`
     ASSUME_TAC THENL
   [MP_TAC (ISPECL [`env:kenv`; `[]:kexpr list`; `s:kexpr`; `ESort u`;
                    `S:st_ops`; `cval:kname->(kname->num)->V`]
              RED_SOUND) THEN
    ASM_SIMP_TAC[REDSEM; SAT_DEF; interp];
    SUBGOAL_THEN
      `!phi rho.
         WellDenoted S cval env val phi rho /\
         WellDenoted S cval env tv phi rho /\
         st_IsTy S (interp S cval env tv phi rho) /\
         st_mem S (interp S cval env val phi rho) (interp S cval env tv phi rho)`
      ASSUME_TAC THENL
    [MP_TAC (ISPECL [`env:kenv`; `[]:kexpr list`; `val:kexpr`; `tv:kexpr`;
                     `S:st_ops`; `cval:kname->(kname->num)->V`]
               INFER_SOUND) THEN
     ASM_REWRITE_TAC[INFERSEM; SAT_DEF];
     SUBGOAL_THEN
       `!phi rho.
          interp S cval env tv phi rho =
          interp S cval env (cv_type (toConstantVal ci)) phi rho`
       ASSUME_TAC THENL
     [MP_TAC (ISPECL [`env:kenv`; `[]:kexpr list`; `tv:kexpr`; `cv_type (toConstantVal ci)`;
                      `S:st_ops`; `cval:kname->(kname->num)->V`]
                DEFEQ_SOUND) THEN
      ASM_SIMP_TAC[DEFEQSEM; SAT_DEF];
      CONJ_TAC THENL
      [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `Level_eval phi u` THEN
        ASM_MESON_TAC[];
        SUBGOAL_THEN
          `interp S cval env val phi (\i:num. st_empty S) = interp S cval env val phi rho`
          SUBST1_TAC THENL
        [MATCH_MP_TAC INTERP_CLOSED_0 THEN ASM_REWRITE_TAC[];
         ASM_MESON_TAC[]]];
       REPEAT GEN_TAC THEN
       UNDISCH_TAC `const_value ci = NONE \/ const_value ci = SOME val` THEN
       STRIP_TAC THEN ASM_REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
       DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC INTERP_CLOSED_0 THEN ASM_REWRITE_TAC[]]]]]]);;


(* Extending EnvModel with a sort-typed or sort-telescope inductive/constructor/quotient constant *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EXTEND_ENVMODEL_SORTTYPE\n%!";;
let EXTEND_ENVMODEL_SORTTYPE = prove
 (`!S env ci.
     SetTheory S /\
     EnvModel S env /\
     ~(isReservedBasisName (ci_name ci)) /\
     Env_find env (ci_name ci) = NONE /\
     is_sort_expr (cv_type (toConstantVal ci)) /\
     const_value ci = NONE
     ==> EnvModel S (MK_env (CONS ci (env_consts env)) (env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ISRESERVEDBASISNAME_FALSE] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MATCH_MP_TAC EXTEND_ENVMODEL_GENERAL THEN
  EXISTS_TAC `\(cval:kname->(kname->num)->V) (psi:kname->num). st_empty S` THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `cv_type (toConstantVal ci) = ESort (dest_sort_level (cv_type (toConstantVal ci)))`
    SUBST1_TAC THENL
  [ASM_MESON_TAC[IS_SORT_EXPR_DEST];
   ASM_SIMP_TAC[WellDenoted; interp; ST_ISTY_TYPEU; ST_EMPTY_MEM_TYPEU]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EXTEND_ENVMODEL_SORTTELE\n%!";;
let EXTEND_ENVMODEL_SORTTELE = prove
 (`!S fuel env ci.
     SetTheory S /\
     EnvModel S env /\
     ~(isReservedBasisName (ci_name ci)) /\
     Env_find env (ci_name ci) = NONE /\
     checkSortTele fuel env (cv_type (toConstantVal ci)) /\
     const_value ci = NONE
     ==> EnvModel S (MK_env (CONS ci (env_consts env)) (env_tables env))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ISRESERVEDBASISNAME_FALSE; checkSortTele] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC))))) THEN
  MP_TAC (ISPECL [`fuel:num`; `env:kenv`; `cv_type (toConstantVal ci)`]
            CHECKCLOSEDTYPE_SOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTEND_ENVMODEL_GENERAL THEN
  EXISTS_TAC `\cval (psi:kname->num). sortTeleVal S cval env (cv_type (toConstantVal ci)) psi (\i:num. st_empty S)` THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `WellDenoted S cval env (cv_type (toConstantVal ci)) phi rho` ASSUME_TAC THENL
  [MP_TAC (ISPECL [`env:kenv`; `[]:kexpr list`; `cv_type (toConstantVal ci)`;
                   `s:kexpr`; `S:st_ops`; `cval:kname->(kname->num)->V`]
             INFER_SOUND) THEN
   ASM_SIMP_TAC[INFERSEM; SAT_DEF];
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN
     `sortTeleVal S cval env (cv_type (toConstantVal ci)) phi (\i:num. st_empty S) =
      sortTeleVal S cval env (cv_type (toConstantVal ci)) phi rho`
     SUBST1_TAC THENL
   [MATCH_MP_TAC SORTTELEVAL_CLOSED_0 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ISSORTTELETY_MEM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ISSORTTELE_IMP_ISSORTTELETY THEN ASM_REWRITE_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EXTEND_ENVMODEL_SORT_OR_TELE\n%!";;
let EXTEND_ENVMODEL_SORT_OR_TELE = prove
 (`!S fuel env ci.
     SetTheory S /\
     EnvModel S env /\
     ~(isReservedBasisName (ci_name ci)) /\
     Env_find env (ci_name ci) = NONE /\
     (is_sort_expr (cv_type (toConstantVal ci)) \/
      checkSortTele fuel env (cv_type (toConstantVal ci))) /\
     const_value ci = NONE
     ==> EnvModel S (MK_env (CONS ci (env_consts env)) (env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
  [MATCH_MP_TAC EXTEND_ENVMODEL_SORTTYPE THEN ASM_REWRITE_TAC[];
   MATCH_MP_TAC EXTEND_ENVMODEL_SORTTELE THEN EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[]]);;

(* Set-theoretic interpretation of Eq (`eqVal`) and its model properties *)
let eqVal = new_definition
  `eqVal S (psi : kname -> num) =
     st_lamV S (st_typeU S (psi uParamName))
       (\A. st_lamV S A (\a. st_lamV S A (\b. st_eqv S a b)))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EQCI_MODEL_PROPS\n%!";;
let EQCI_MODEL_PROPS = prove
 (`!S cval env phi rho.
     SetTheory S
     ==> WellDenoted S cval env eqType phi rho /\
         st_IsTy S (interp S cval env eqType phi rho) /\
         st_mem S (eqVal S phi) (interp S cval env eqType phi rho)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[eqType; WellDenoted; interp; LEVEL_EVAL; ONE; vpush; eqVal] THEN
  CONJ_TAC THENL
  [ASM_SIMP_TAC[ST_ISTY_PIV];
   MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_TYPEU] THEN
   REPEAT STRIP_TAC THEN REWRITE_TAC[st_typeU] THEN
   ASM_SIMP_TAC[ST_EQV_MEM_UNIV_ZERO]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LEVEL_SUBSTFN_UPARAM_SINGLE\n%!";;
let LEVEL_SUBSTFN_UPARAM_SINGLE = prove
 (`!phi u. Level_substFn phi [uParamName] [u] uParamName = Level_eval phi u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] EQVAL_BETA\n%!";;
let EQVAL_BETA = prove
 (`!S u phi A a b.
     SetTheory S /\
     st_mem S A (st_typeU S (Level_eval phi u)) /\
     st_mem S a A /\
     st_mem S b A
     ==> st_app S (st_app S (st_app S
           (eqVal S (Level_substFn phi [uParamName] [u])) A) a) b =
         st_eqv S a b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eqVal; LEVEL_SUBSTFN_UPARAM_SINGLE] THEN
  ASM_SIMP_TAC[ST_APP_LAMV_ALL]);;

module Complete_nat = Nat_install.Make(struct
  let facts = ["natName",natName;"natZeroName",natZeroName;"natSuccName",natSuccName;"natRecName",natRecName;"falseName",falseName;"emptyName",emptyName;"eqName",eqName;"uParamName",uParamName;"cv_name",cv_name;"cv_type",cv_type;"cv_lparams",cv_lparams;"ci_name",ci_name;"toConstantVal",toConstantVal;"const_value",const_value;"env_consts",env_consts;"env_tables",env_tables;"ENV_FIND",ENV_FIND;"find_const",find_const;"interp",interp;"WellDenoted",WellDenoted;"vpush",vpush;"LEVEL_EVAL",LEVEL_EVAL;"INTERP_ECONST_SOME",INTERP_ECONST_SOME;"extend_cval",extend_cval;"ENVMODEL_DEF",ENVMODEL_DEF;"EXTEND_ENVMODEL_PRED",EXTEND_ENVMODEL_PRED;"ST_PIV_CONGR",ST_PIV_CONGR]
end);;
include Complete_nat;;
module Complete_zero = Zero_install.Make(struct
  let facts = ["falseName",falseName;"emptyName",emptyName;"eqName",eqName;"falseRecName",falseRecName;"emptyRecName",emptyRecName;"uParamName",uParamName;"falseCI",falseCI;"emptyCI",emptyCI;"cv_name",cv_name;"cv_type",cv_type;"cv_lparams",cv_lparams;"ci_name",ci_name;"toConstantVal",toConstantVal;"const_value",const_value;"env_consts",env_consts;"env_tables",env_tables;"ENV_FIND",ENV_FIND;"find_const",find_const;"interp",interp;"WellDenoted",WellDenoted;"vpush",vpush;"LEVEL_EVAL",LEVEL_EVAL;"extend_cval",extend_cval;"ENVMODEL_DEF",ENVMODEL_DEF;"EXTEND_ENVMODEL_PRED",EXTEND_ENVMODEL_PRED;"FALSE_EMPTY_EQ_DISTINCT",FALSE_EMPTY_EQ_DISTINCT;"n_add",n_add]
end);;
include Complete_zero;;
module Complete_eq = Eq_install.Make(struct
  let facts = ["falseName",falseName;"emptyName",emptyName;"eqName",eqName;"eqReflName",eqReflName;"eqRecName",eqRecName;"uParamName",uParamName;"u1ParamName",u1ParamName;"eqCI",eqCI;"eqType",eqType;"eqVal",eqVal;"EQCI_MODEL_PROPS",EQCI_MODEL_PROPS;"EQVAL_BETA",EQVAL_BETA;"cv_name",cv_name;"cv_type",cv_type;"cv_lparams",cv_lparams;"ci_name",ci_name;"toConstantVal",toConstantVal;"const_value",const_value;"env_consts",env_consts;"env_tables",env_tables;"ENV_FIND",ENV_FIND;"find_const",find_const;"interp",interp;"WellDenoted",WellDenoted;"vpush",vpush;"LEVEL_EVAL",LEVEL_EVAL;"LEVEL_SUBSTFN_UPARAM_SINGLE",LEVEL_SUBSTFN_UPARAM_SINGLE;"INTERP_ECONST_SOME",INTERP_ECONST_SOME;"extend_cval",extend_cval;"ENVMODEL_DEF",ENVMODEL_DEF;"EXTEND_ENVMODEL_PRED",EXTEND_ENVMODEL_PRED;"FALSE_EMPTY_EQ_DISTINCT",FALSE_EMPTY_EQ_DISTINCT;"n_add",n_add;"ST_PIV_CONGR",ST_PIV_CONGR]
end);;
include Complete_eq;;
module Complete_quot = Quot_install.Make(struct
  let facts = ["falseName",falseName;"emptyName",emptyName;"eqName",eqName;"quotName",quotName;"quotMkName",quotMkName;"quotLiftName",quotLiftName;"quotIndName",quotIndName;"quotSoundName",quotSoundName;"uParamName",uParamName;"vParamName",vParamName;"eqCI",eqCI;"cv_name",cv_name;"cv_type",cv_type;"cv_lparams",cv_lparams;"ci_name",ci_name;"toConstantVal",toConstantVal;"const_value",const_value;"env_consts",env_consts;"env_tables",env_tables;"ENV_FIND",ENV_FIND;"find_const",find_const;"interp",interp;"WellDenoted",WellDenoted;"vpush",vpush;"LEVEL_EVAL",LEVEL_EVAL;"LEVEL_SUBSTFN_UPARAM_SINGLE",LEVEL_SUBSTFN_UPARAM_SINGLE;"INTERP_ECONST_SOME",INTERP_ECONST_SOME;"extend_cval",extend_cval;"ENVMODEL_DEF",ENVMODEL_DEF;"EXTEND_ENVMODEL_PRED",EXTEND_ENVMODEL_PRED;"n_add",n_add;"ST_PIV_CONGR",ST_PIV_CONGR;"EM_EQ_LAW",EM_EQ_LAW]
end);;
include Complete_quot;;

(* Pure syntactic single-step declaration checker (`checkDecl`, `checkDeclsPure`) *)
let is_ci_ind = new_recursive_definition constant_info_RECURSION
  `(!cv. is_ci_ind (CIAxiom cv) <=> F) /\
   (!cv v h. is_ci_ind (CIDefn cv v h) <=> F) /\
   (!cv. is_ci_ind (CIThm cv) <=> F) /\
   (!cv caps. is_ci_ind (CIIndAll cv caps) <=> T) /\
   (!cv np nf. is_ci_ind (CICtor cv np nf) <=> F) /\
   (!cv mj rp rls. is_ci_ind (CIRec cv mj rp rls) <=> F)`;;
let is_ci_ind = CONJ is_ci_ind (prove (`!cv. is_ci_ind (CIInd cv) <=> T`, REWRITE_TAC[CIInd; is_ci_ind]));;

let is_ci_ctor = new_recursive_definition constant_info_RECURSION
  `(!cv. is_ci_ctor (CIAxiom cv) <=> F) /\
   (!cv v h. is_ci_ctor (CIDefn cv v h) <=> F) /\
   (!cv. is_ci_ctor (CIThm cv) <=> F) /\
   (!cv caps. is_ci_ctor (CIIndAll cv caps) <=> F) /\
   (!cv np nf. is_ci_ctor (CICtor cv np nf) <=> T) /\
   (!cv mj rp rls. is_ci_ctor (CIRec cv mj rp rls) <=> F)`;;
let is_ci_ctor = CONJ is_ci_ctor (prove (`!cv. is_ci_ctor (CIInd cv) <=> F`, REWRITE_TAC[CIInd; is_ci_ctor]));;

let is_ci_rec = new_recursive_definition constant_info_RECURSION
  `(!cv. is_ci_rec (CIAxiom cv) <=> F) /\
   (!cv v h. is_ci_rec (CIDefn cv v h) <=> F) /\
   (!cv. is_ci_rec (CIThm cv) <=> F) /\
   (!cv caps. is_ci_rec (CIIndAll cv caps) <=> F) /\
   (!cv np nf. is_ci_rec (CICtor cv np nf) <=> F) /\
   (!cv mj rp rls. is_ci_rec (CIRec cv mj rp rls) <=> is_some (rec_rules_value rls))`;;
let is_ci_rec = CONJ is_ci_rec (prove (`!cv. is_ci_rec (CIInd cv) <=> F`, REWRITE_TAC[CIInd; is_ci_rec]));;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_CI_IND_CONST_VALUE\n%!";;
let IS_CI_IND_CONST_VALUE = prove
 (`!ci. is_ci_ind ci ==> const_value ci = NONE`,
  MATCH_MP_TAC constant_info_INDUCT THEN
  REWRITE_TAC[is_ci_ind; const_value]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_CI_CTOR_CONST_VALUE\n%!";;
let IS_CI_CTOR_CONST_VALUE = prove
 (`!ci. is_ci_ctor ci ==> const_value ci = NONE`,
  MATCH_MP_TAC constant_info_INDUCT THEN
  REWRITE_TAC[is_ci_ctor; const_value]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] IS_CI_REC_CONST_VALUE\n%!";;
let IS_CI_REC_CONST_VALUE = prove
 (`!ci. is_ci_rec ci ==> const_value ci = NONE`,
  MATCH_MP_TAC constant_info_INDUCT THEN REWRITE_TAC[is_ci_rec; const_value]);;

let checkBasisKind = new_recursive_definition basis_kind_RECURSION
  `(!env. checkBasisKind BasisFalse env =
      if ~(Env_find env falseName = NONE) then INL (ErrAlreadyDeclared falseName)
      else if ~(Env_find (z_falseEnv env) falseRecName = NONE) then INL (ErrAlreadyDeclared falseRecName)
      else INR (z_falseInstalled env)) /\
   (!env. checkBasisKind BasisEmpty env =
      if ~(Env_find env emptyName = NONE) then INL (ErrAlreadyDeclared emptyName)
      else if ~(Env_find (z_emptyEnv env) emptyRecName = NONE) then INL (ErrAlreadyDeclared emptyRecName)
      else INR (z_emptyInstalled env)) /\
   (!env. checkBasisKind BasisEq env =
      if ~(Env_find env eqName = NONE) then INL (ErrAlreadyDeclared eqName)
      else if ~(Env_find (e_eqEnv env) eqReflName = NONE) then INL (ErrAlreadyDeclared eqReflName)
      else if ~(Env_find (e_reflEnv env) eqRecName = NONE) then INL (ErrAlreadyDeclared eqRecName)
      else INR (e_installedEnv env)) /\
   (!env. checkBasisKind BasisNat env =
      if ~(Env_find env natName = NONE) then INL (ErrAlreadyDeclared natName)
      else if ~(Env_find (n_natEnv env) natZeroName = NONE) then INL (ErrAlreadyDeclared natZeroName)
      else if ~(Env_find (n_zeroEnv env) natSuccName = NONE) then INL (ErrAlreadyDeclared natSuccName)
      else if ~(Env_find (n_succEnv env) natRecName = NONE) then INL (ErrAlreadyDeclared natRecName)
      else INR (n_installedEnv env)) /\
   (!env. checkBasisKind BasisQuot env =
      if ~(Env_find env eqName = SOME eqCI) then INL ErrUnsupported
      else if ~(Env_find env quotName = NONE) then INL (ErrAlreadyDeclared quotName)
      else if ~(Env_find (q_formerEnv env) quotMkName = NONE) then INL (ErrAlreadyDeclared quotMkName)
      else if ~(Env_find (q_mkEnv env) quotLiftName = NONE) then INL (ErrAlreadyDeclared quotLiftName)
      else if ~(Env_find (q_liftEnv env) quotIndName = NONE) then INL (ErrAlreadyDeclared quotIndName)
      else if ~(Env_find (q_indEnv env) quotSoundName = NONE) then INL (ErrAlreadyDeclared quotSoundName)
      else INR (q_installedEnv env))`;;

let checkIndRec = new_recursive_definition list_RECURSION
  `(!fuel env1. checkIndRec fuel ([] : constant_info list) (env1 : kenv) = INL ErrUnsupported) /\
   (!fuel ciRec rest env1.
      checkIndRec fuel (CONS ciRec rest) env1 =
      if ~(rest = []) \/ ~(is_ci_rec ciRec) then INL ErrUnsupported
      else if isReservedBasisName (ci_name ciRec) then INL (ErrReservedName (ci_name ciRec))
      else if ~(Env_find env1 (ci_name ciRec) = NONE) then INL (ErrAlreadyDeclared (ci_name ciRec))
      else if checkClosedTypeAndVal fuel env1 (cv_type (toConstantVal ciRec)) (dest_some (const_value ciRec))
      then INR (MK_env (CONS ciRec (env_consts env1)) (env_tables env1))
      else INL (ErrTypeMismatch (ci_name ciRec)))`;;

let checkIndRest = new_recursive_definition list_RECURSION
  `(!fuel env1. checkIndRest fuel ([] : constant_info list) (env1 : kenv) = INR env1) /\
   (!fuel ci2 rest env1.
      checkIndRest fuel (CONS ci2 rest) env1 =
      if rest = [] then checkIndRec fuel [ci2] env1
      else if ~(is_ci_ctor ci2) then INL ErrUnsupported
      else if isReservedBasisName (ci_name ci2) then INL (ErrReservedName (ci_name ci2))
      else if ~(Env_find env1 (ci_name ci2) = NONE) then INL (ErrAlreadyDeclared (ci_name ci2))
      else if is_sort_expr (cv_type (toConstantVal ci2)) \/
              checkSortTele fuel env1 (cv_type (toConstantVal ci2))
      then checkIndRec fuel rest (MK_env (CONS ci2 (env_consts env1)) (env_tables env1))
      else INL (ErrIllFormedDecl (ci_name ci2)))`;;

let checkIndBlock = new_recursive_definition list_RECURSION
  `(!fuel env. checkIndBlock fuel ([] : constant_info list) (env : kenv) = INL ErrUnsupported) /\
   (!fuel ci1 rest env.
      checkIndBlock fuel (CONS ci1 rest) env =
      if ~(is_ci_ind ci1) then INL ErrUnsupported
      else if isReservedBasisName (ci_name ci1) then INL (ErrReservedName (ci_name ci1))
      else if ~(Env_find env (ci_name ci1) = NONE) then INL (ErrAlreadyDeclared (ci_name ci1))
      else if is_sort_expr (cv_type (toConstantVal ci1)) \/
              checkSortTele fuel env (cv_type (toConstantVal ci1))
      then checkIndRest fuel rest (MK_env (CONS ci1 (env_consts env)) (env_tables env))
      else INL (ErrIllFormedDecl (ci_name ci1)))`;;

let checkDeclBody = new_recursive_definition declaration_RECURSION
  `(!fuel cv env. checkDeclBody fuel (DeclAxiom cv) env = INL ErrUnsupported) /\
   (!fuel cv val hint env. checkDeclBody fuel (DeclDefn cv val hint) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else if checkClosedTypeAndVal fuel env (cv_type cv) val
      then INR (MK_env (CONS (CIDefn cv val hint) (env_consts env)) (env_tables env))
      else INL (ErrTypeMismatch (cv_name cv))) /\
   (!fuel cv val env. checkDeclBody fuel (DeclThm cv val) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else if checkClosedTypeAndVal fuel env (cv_type cv) val
      then INR (MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env))
      else INL (ErrTypeMismatch (cv_name cv))) /\
   (!fuel cv val env. checkDeclBody fuel (DeclOpaque cv val) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else if checkClosedTypeAndVal fuel env (cv_type cv) val
      then INR (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env))
      else INL (ErrTypeMismatch (cv_name cv))) /\
   (!fuel bk env. checkDeclBody fuel (DeclBasis bk) env = checkBasisKind bk env) /\
   (!fuel blk np env. checkDeclBody fuel (DeclInd blk np) env = checkIndBlock fuel blk env) /\
   (!fuel qk cv env. checkDeclBody fuel (DeclQuot qk cv) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else if is_sort_expr (cv_type cv) \/ checkSortTele fuel env (cv_type cv)
      then INR (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env))
      else INL (ErrIllFormedDecl (cv_name cv)))`;;

let checkDecl = new_definition
  `checkDecl fuel (mode : check_mode) (env : kenv) (d : kdeclaration) =
     if ~(verifiedChecks mode) then INL ErrUnsupported
     else checkDeclBody fuel d env`;;

let sum_bind = new_recursive_definition sum_RECURSION
  `(!e:kernel_error. !k. sum_bind (INL e) k = INL e) /\
   (!x:'a. !k:'a -> kernel_error + 'b. sum_bind (INR x) k = k x)`;;

let checkDeclsPure_go = new_recursive_definition list_RECURSION
  `(!fuel mode env. checkDeclsPure_go fuel mode ([] : kdeclaration list) (env : kenv) = INR env) /\
   (!fuel mode d rest env.
      checkDeclsPure_go fuel mode (CONS d rest) env =
      sum_bind (checkDecl fuel mode env d) (checkDeclsPure_go fuel mode rest))`;;

let checkDeclsPure = new_definition
  `checkDeclsPure mode (pins : nat_op_pin_set) ds =
     if is_sort_expr (pin_div pins) /\ is_sort_expr (pin_mod pins)
     then checkDeclsPure_go defaultFuel mode ds Env_empty
     else INL ErrUnsupported`;;

(* ------------------------------------------------------------------------- *)
(* 7. Soundness of `checkDecl`, `checkDeclsPure`, and Two-Phase `checkDecls` *)
(*    Ported from ConLeche/Model/Fold.lean, Capstone.lean, MainTheorem.lean  *)
(* ------------------------------------------------------------------------- *)

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKBASISKIND_PRESERVES\n%!";;
let CHECKBASISKIND_PRESERVES = prove
 (`!bk S env env'.
     SetTheory S /\ EnvModel S env /\ checkBasisKind bk env = INR env'
     ==> EnvModel S env'`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[checkBasisKind; distinctness "sum"] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES]) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THENL
  [(* BasisEq *)
   MATCH_MP_TAC E_INSTALL_MODEL THEN ASM_REWRITE_TAC[];
   (* BasisNat: all four values are constructed from the primitive model. *)
   MATCH_MP_TAC N_INSTALL_MODEL THEN ASM_REWRITE_TAC[];
   (* BasisEmpty *)
   MATCH_MP_TAC Z_EMPTY_INSTALL THEN ASM_REWRITE_TAC[];
   (* BasisFalse *)
   MATCH_MP_TAC Z_FALSE_INSTALL THEN ASM_REWRITE_TAC[];
   (* BasisQuot *)
   MATCH_MP_TAC Q_INSTALL_MODEL THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKINDREC_PRESERVES\n%!";;
let CHECKINDREC_PRESERVES = prove
 (`!rest S fuel env1 env'.
     SetTheory S /\ EnvModel S env1 /\ checkIndRec fuel rest env1 = INR env'
     ==> EnvModel S env'`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[checkIndRec; distinctness "sum"];
   REPEAT GEN_TAC THEN REWRITE_TAC[checkIndRec] THEN
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES; DE_MORGAN_THM]) THEN
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC EXTEND_ENVMODEL_CHECKED THEN
   MAP_EVERY EXISTS_TAC [`fuel:num`; `dest_some (const_value h)`] THEN
   ASM_REWRITE_TAC[] THEN
   DISJ1_TAC THEN MATCH_MP_TAC IS_CI_REC_CONST_VALUE THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKINDREST_PRESERVES\n%!";;
let CHECKINDREST_PRESERVES = prove
 (`!rest S fuel env1 env'.
     SetTheory S /\ EnvModel S env1 /\ checkIndRest fuel rest env1 = INR env'
     ==> EnvModel S env'`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[checkIndRest; injectivity "sum"] THEN MESON_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[checkIndRest] THEN
   COND_CASES_TAC THENL
   [MESON_TAC[CHECKINDREC_PRESERVES];
    REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES; DE_MORGAN_THM]) THEN
    STRIP_TAC THEN MATCH_MP_TAC CHECKINDREC_PRESERVES THEN
    MAP_EVERY EXISTS_TAC [`t:constant_info list`; `fuel:num`;
                          `MK_env (CONS h (env_consts env1)) (env_tables env1)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EXTEND_ENVMODEL_SORT_OR_TELE THEN
    EXISTS_TAC `fuel:num` THEN ASM_SIMP_TAC[IS_CI_CTOR_CONST_VALUE]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKINDBLOCK_PRESERVES\n%!";;
let CHECKINDBLOCK_PRESERVES = prove
 (`!blk S fuel env env'.
     SetTheory S /\ EnvModel S env /\ checkIndBlock fuel blk env = INR env'
     ==> EnvModel S env'`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[checkIndBlock; distinctness "sum"];
   REPEAT GEN_TAC THEN REWRITE_TAC[checkIndBlock] THEN
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"]) THEN
   RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES; DE_MORGAN_THM]) THEN
   STRIP_TAC THEN MATCH_MP_TAC CHECKINDREST_PRESERVES THEN
   MAP_EVERY EXISTS_TAC [`t:constant_info list`; `fuel:num`;
                         `MK_env (CONS h (env_consts env)) (env_tables env)`] THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EXTEND_ENVMODEL_SORT_OR_TELE THEN
   EXISTS_TAC `fuel:num` THEN ASM_SIMP_TAC[IS_CI_IND_CONST_VALUE]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKDECLBODY_PRESERVES\n%!";;
let CHECKDECLBODY_PRESERVES = prove
 (`!d S fuel env env'.
     SetTheory S /\ EnvModel S env /\ checkDeclBody fuel d env = INR env'
     ==> EnvModel S env'`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[checkDeclBody; distinctness "sum"] THENL
  [(* DeclDefn *)
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES; DE_MORGAN_THM]) THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC EXTEND_ENVMODEL_CHECKED THEN
   MAP_EVERY EXISTS_TAC [`fuel:num`; `a1:kexpr`] THEN
   ASM_REWRITE_TAC[ci_name; toConstantVal; const_value];
   (* DeclThm *)
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES; DE_MORGAN_THM]) THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC EXTEND_ENVMODEL_CHECKED THEN
   MAP_EVERY EXISTS_TAC [`fuel:num`; `a1:kexpr`] THEN
   ASM_REWRITE_TAC[ci_name; toConstantVal; const_value];
   (* DeclOpaque *)
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES; DE_MORGAN_THM]) THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC EXTEND_ENVMODEL_CHECKED THEN
   MAP_EVERY EXISTS_TAC [`fuel:num`; `a1:kexpr`] THEN
   ASM_REWRITE_TAC[ci_name; toConstantVal; const_value];
   (* DeclBasis *)
   MESON_TAC[CHECKBASISKIND_PRESERVES];
   (* DeclInd *)
   MESON_TAC[CHECKINDBLOCK_PRESERVES];
   (* DeclQuot *)
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES; DE_MORGAN_THM]) THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC EXTEND_ENVMODEL_SORT_OR_TELE THEN
   EXISTS_TAC `fuel:num` THEN
   ASM_REWRITE_TAC[ci_name; toConstantVal; const_value]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKDECL_PRESERVES\n%!";;
let CHECKDECL_PRESERVES = prove
 (`!S fuel mode env env' d.
     SetTheory S /\ EnvModel S env /\ checkDecl fuel mode env d = INR env'
     ==> EnvModel S env'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[checkDecl] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"] THEN
  MESON_TAC[CHECKDECLBODY_PRESERVES]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKDECLSPURE_GO_PRESERVES\n%!";;
let CHECKDECLSPURE_GO_PRESERVES = prove
 (`!ds S fuel mode env envFinal.
     SetTheory S /\ EnvModel S env /\
     checkDeclsPure_go fuel mode ds env = INR envFinal
     ==> EnvModel S envFinal`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[checkDeclsPure_go; injectivity "sum"] THEN
   MESON_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[checkDeclsPure_go] THEN
   SUM_CASES_TAC `checkDecl fuel mode env h` THEN
   REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   ASM_MESON_TAC[CHECKDECL_PRESERVES]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKDECLSPURE_SOUND\n%!";;
let CHECKDECLSPURE_SOUND = prove
 (`!S mode pins ds env.
     SetTheory S /\ checkDeclsPure mode pins ds = INR env
     ==> EnvModel S env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[checkDeclsPure] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"] THEN
  MESON_TAC[ENVMODEL_EMPTY; CHECKDECLSPURE_GO_PRESERVES]);;

(* Two-phase cached declaration checker (`InstallRun`, `InstalledEnv`, `GroupChecked`, `FullyChecked`, `checkDecls`) *)
let pending_check_INDUCT, pending_check_RECURSION = define_type
  "pending_check = PCNone
                 | PCTypeAndVal kenv kname kdeclaration kenv";;

let installBasisKind = new_recursive_definition basis_kind_RECURSION
  `(!env. installBasisKind BasisFalse env =
      if ~(Env_find env falseName = NONE) then INL (ErrAlreadyDeclared falseName)
      else if ~(Env_find (z_falseEnv env) falseRecName = NONE) then INL (ErrAlreadyDeclared falseRecName)
      else INR (z_falseInstalled env,
                PCTypeAndVal env falseName (DeclBasis BasisFalse) (z_falseInstalled env))) /\
   (!env. installBasisKind BasisEmpty env =
      if ~(Env_find env emptyName = NONE) then INL (ErrAlreadyDeclared emptyName)
      else if ~(Env_find (z_emptyEnv env) emptyRecName = NONE) then INL (ErrAlreadyDeclared emptyRecName)
      else INR (z_emptyInstalled env,
                PCTypeAndVal env emptyName (DeclBasis BasisEmpty) (z_emptyInstalled env))) /\
   (!env. installBasisKind BasisEq env =
      if ~(Env_find env eqName = NONE) then INL (ErrAlreadyDeclared eqName)
      else if ~(Env_find (e_eqEnv env) eqReflName = NONE) then INL (ErrAlreadyDeclared eqReflName)
      else if ~(Env_find (e_reflEnv env) eqRecName = NONE) then INL (ErrAlreadyDeclared eqRecName)
      else INR (e_installedEnv env,
                PCTypeAndVal env eqName (DeclBasis BasisEq) (e_installedEnv env))) /\
   (!env. installBasisKind BasisNat env =
      if ~(Env_find env natName = NONE) then INL (ErrAlreadyDeclared natName)
      else if ~(Env_find (n_natEnv env) natZeroName = NONE) then INL (ErrAlreadyDeclared natZeroName)
      else if ~(Env_find (n_zeroEnv env) natSuccName = NONE) then INL (ErrAlreadyDeclared natSuccName)
      else if ~(Env_find (n_succEnv env) natRecName = NONE) then INL (ErrAlreadyDeclared natRecName)
      else INR (n_installedEnv env,
                PCTypeAndVal env natName (DeclBasis BasisNat) (n_installedEnv env))) /\
   (!env. installBasisKind BasisQuot env =
      if ~(Env_find env eqName = SOME eqCI) then INL ErrUnsupported
      else if ~(Env_find env quotName = NONE) then INL (ErrAlreadyDeclared quotName)
      else if ~(Env_find (q_formerEnv env) quotMkName = NONE) then INL (ErrAlreadyDeclared quotMkName)
      else if ~(Env_find (q_mkEnv env) quotLiftName = NONE) then INL (ErrAlreadyDeclared quotLiftName)
      else if ~(Env_find (q_liftEnv env) quotIndName = NONE) then INL (ErrAlreadyDeclared quotIndName)
      else if ~(Env_find (q_indEnv env) quotSoundName = NONE) then INL (ErrAlreadyDeclared quotSoundName)
      else INR (q_installedEnv env,
                PCTypeAndVal env quotName (DeclBasis BasisQuot) (q_installedEnv env)))`;;

let installIndRec = new_recursive_definition list_RECURSION
  `(!d env env1. installIndRec d env ([] : constant_info list) (env1 : kenv) =
      INL ErrUnsupported) /\
   (!d env ciRec rest env1.
      installIndRec d env (CONS ciRec rest) env1 =
      if ~(rest = []) \/ ~(is_ci_rec ciRec) then INL ErrUnsupported
      else if isReservedBasisName (ci_name ciRec) then INL (ErrReservedName (ci_name ciRec))
      else if ~(Env_find env1 (ci_name ciRec) = NONE) then INL (ErrAlreadyDeclared (ci_name ciRec))
      else INR (MK_env (CONS ciRec (env_consts env1)) (env_tables env1),
                PCTypeAndVal env (ci_name ciRec) d
                  (MK_env (CONS ciRec (env_consts env1)) (env_tables env1))))`;;

let installIndRest = new_recursive_definition list_RECURSION
  `(!d env env1. installIndRest d env ([] : constant_info list) (env1 : kenv) =
      INR (env1, PCTypeAndVal env NAnon d env1)) /\
   (!d env ci2 rest env1.
      installIndRest d env (CONS ci2 rest) env1 =
      if rest = [] then installIndRec d env [ci2] env1
      else if ~(is_ci_ctor ci2) then INL ErrUnsupported
      else if isReservedBasisName (ci_name ci2) then INL (ErrReservedName (ci_name ci2))
      else if ~(Env_find env1 (ci_name ci2) = NONE) then INL (ErrAlreadyDeclared (ci_name ci2))
      else if isSortTele (cv_type (toConstantVal ci2))
      then installIndRec d env rest (MK_env (CONS ci2 (env_consts env1)) (env_tables env1))
      else INL (ErrIllFormedDecl (ci_name ci2)))`;;

let installIndBlock = new_recursive_definition list_RECURSION
  `(!d env. installIndBlock d ([] : constant_info list) (env : kenv) = INL ErrUnsupported) /\
   (!d ci1 rest env.
      installIndBlock d (CONS ci1 rest) env =
      if ~(is_ci_ind ci1) then INL ErrUnsupported
      else if isReservedBasisName (ci_name ci1) then INL (ErrReservedName (ci_name ci1))
      else if ~(Env_find env (ci_name ci1) = NONE) then INL (ErrAlreadyDeclared (ci_name ci1))
      else if isSortTele (cv_type (toConstantVal ci1))
      then installIndRest d env rest (MK_env (CONS ci1 (env_consts env)) (env_tables env))
      else INL (ErrIllFormedDecl (ci_name ci1)))`;;

let installDeclBody = new_recursive_definition declaration_RECURSION
  `(!cv env. installDeclBody (DeclAxiom cv) env = INL ErrUnsupported) /\
   (!cv val hint env. installDeclBody (DeclDefn cv val hint) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else INR (MK_env (CONS (CIDefn cv val hint) (env_consts env)) (env_tables env),
                PCTypeAndVal env (cv_name cv) (DeclDefn cv val hint)
                  (MK_env (CONS (CIDefn cv val hint) (env_consts env)) (env_tables env)))) /\
   (!cv val env. installDeclBody (DeclThm cv val) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else INR (MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env),
                PCTypeAndVal env (cv_name cv) (DeclThm cv val)
                  (MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env)))) /\
   (!cv val env. installDeclBody (DeclOpaque cv val) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else INR (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env),
                PCTypeAndVal env (cv_name cv) (DeclOpaque cv val)
                  (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env)))) /\
   (!bk env. installDeclBody (DeclBasis bk) env = installBasisKind bk env) /\
   (!blk np env. installDeclBody (DeclInd blk np) env = installIndBlock (DeclInd blk np) blk env) /\
   (!qk cv env. installDeclBody (DeclQuot qk cv) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else if isSortTele (cv_type cv)
      then INR (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env),
                PCTypeAndVal env (cv_name cv) (DeclQuot qk cv)
                  (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env)))
      else INL (ErrIllFormedDecl (cv_name cv)))`;;

let installDeclStep = new_definition
  `installDeclStep (mode : check_mode) (env : kenv) (d : kdeclaration) =
     if ~(verifiedChecks mode) then INL ErrUnsupported
     else installDeclBody d env`;;

let installAll = new_recursive_definition list_RECURSION
  `(!mode env. installAll mode ([] : kdeclaration list) (env : kenv) =
      INR (env, ([] : pending_check list))) /\
   (!mode d rest env.
      installAll mode (CONS d rest) env =
      sum_bind (installDeclStep mode env d)
        (\p. sum_bind (installAll mode rest (FST p))
               (\q. INR (FST q, CONS (SND p) (SND q)))))`;;

let checkPending = new_recursive_definition pending_check_RECURSION
  `(!fuel mode. checkPending fuel mode PCNone = NONE) /\
   (!fuel mode env c d env'.
      checkPending fuel mode (PCTypeAndVal env c d env') =
      if checkDecl fuel mode env d = INR env' then NONE
      else SOME (ErrTypeMismatch c))`;;

let checkPendingList = new_recursive_definition list_RECURSION
  `(!fuel mode. checkPendingList fuel mode ([] : pending_check list) = NONE) /\
   (!fuel mode pc rest.
      checkPendingList fuel mode (CONS pc rest) =
      if checkPending fuel mode pc = NONE then checkPendingList fuel mode rest
      else checkPending fuel mode pc)`;;

let INSTALLRUN_RULES, INSTALLRUN_INDUCT, INSTALLRUN_CASES = new_inductive_definition
  `(!mode env. InstallRun mode env [] env []) /\
   (!mode env env' envFinal d rest pc pcs.
      installDeclStep mode env d = INR (env', pc) /\
      InstallRun mode env' rest envFinal pcs
      ==> InstallRun mode env (CONS d rest) envFinal (CONS pc pcs))`;;

let INSTALLEDENV = new_definition
  `InstalledEnv mode ds env pcs <=> InstallRun mode Env_empty ds env pcs`;;

let GROUPCHECKED = new_definition
  `GroupChecked fuel mode pcs <=> (!pc. MEM pc pcs ==> checkPending fuel mode pc = NONE)`;;

let FULLYCHECKED = new_definition
  `FullyChecked mode pins ds env <=>
     (is_sort_expr (pin_div pins) /\ is_sort_expr (pin_mod pins)) /\
     (?pcs. InstalledEnv mode ds env pcs /\ GroupChecked defaultFuel mode pcs)`;;

let checkDecls = new_definition
  `checkDecls mode (pins : nat_op_pin_set) ds =
     if is_sort_expr (pin_div pins) /\ is_sort_expr (pin_mod pins)
     then sum_bind (installAll mode ds Env_empty)
            (\p. if checkPendingList defaultFuel mode (SND p) = NONE then INR (FST p)
                 else INL ErrUnsupported)
     else INL ErrUnsupported`;;

(* Equivalence between installAll and InstallRun *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLALL_IMP_INSTALLRUN\n%!";;
let INSTALLALL_IMP_INSTALLRUN = prove
 (`!ds mode env envFinal pcs.
     installAll mode ds env = INR (envFinal, pcs)
     ==> InstallRun mode env ds envFinal pcs`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[installAll; injectivity "sum"; PAIR_EQ] THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
   FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[INSTALLRUN_RULES];
   REPEAT GEN_TAC THEN REWRITE_TAC[installAll] THEN
   SUM_CASES_TAC `installDeclStep mode env h` THEN
   REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   X_CHOOSE_THEN `env1:kenv` (X_CHOOSE_THEN `pc1:pending_check` SUBST_ALL_TAC)
     (ISPEC `a:kenv#pending_check` PAIR_SURJECTIVE) THEN
   REWRITE_TAC[FST; SND] THEN
   SUM_CASES_TAC `installAll mode t env1` THEN
   REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   X_CHOOSE_THEN `env2:kenv` (X_CHOOSE_THEN `pcs2:pending_check list` SUBST_ALL_TAC)
     (ISPEC `a':kenv#(pending_check list)` PAIR_SURJECTIVE) THEN
   REWRITE_TAC[FST; SND; injectivity "sum"; PAIR_EQ] THEN
   STRIP_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
   FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
   MATCH_MP_TAC (CONJUNCT2 INSTALLRUN_RULES) THEN
   EXISTS_TAC `env1:kenv` THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLRUN_IMP_INSTALLALL\n%!";;
let INSTALLRUN_IMP_INSTALLALL = prove
 (`!mode env ds envFinal pcs.
     InstallRun mode env ds envFinal pcs
     ==> installAll mode ds env = INR (envFinal, pcs)`,
  MATCH_MP_TAC INSTALLRUN_INDUCT THEN CONJ_TAC THENL
  [REWRITE_TAC[installAll];
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   ASM_REWRITE_TAC[installAll; sum_bind; FST; SND]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLALL_INSTALLRUN\n%!";;
let INSTALLALL_INSTALLRUN = prove
 (`!ds mode env envFinal pcs.
     installAll mode ds env = INR (envFinal, pcs) <=>
     InstallRun mode env ds envFinal pcs`,
  MESON_TAC[INSTALLALL_IMP_INSTALLRUN; INSTALLRUN_IMP_INSTALLALL]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKPENDINGLIST_GROUPCHECKED\n%!";;
let CHECKPENDINGLIST_GROUPCHECKED = prove
 (`!pcs fuel mode.
     checkPendingList fuel mode pcs = NONE <=> GroupChecked fuel mode pcs`,
  REWRITE_TAC[GROUPCHECKED] THEN
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[checkPendingList; MEM];
   REPEAT GEN_TAC THEN REWRITE_TAC[checkPendingList; MEM] THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
   ASM_MESON_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKDECLS_FULLYCHECKED\n%!";;
let CHECKDECLS_FULLYCHECKED = prove
 (`!mode pins ds env.
     checkDecls mode pins ds = INR env <=> FullyChecked mode pins ds env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[checkDecls; FULLYCHECKED; INSTALLEDENV;
                                  GSYM INSTALLALL_INSTALLRUN;
                                  GSYM CHECKPENDINGLIST_GROUPCHECKED] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum"] THEN
  SUM_CASES_TAC `installAll mode ds Env_empty` THEN
  REWRITE_TAC[sum_bind; distinctness "sum"; injectivity "sum"] THEN
  X_CHOOSE_THEN `env1:kenv` (X_CHOOSE_THEN `pcs1:pending_check list` SUBST_ALL_TAC)
    (ISPEC `a:kenv#(pending_check list)` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[FST; SND; PAIR_EQ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum"; injectivity "sum"] THEN
  ASM_MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLBASISKIND_PC\n%!";;
let INSTALLBASISKIND_PC = prove
 (`!bk env env' pc.
     installBasisKind bk env = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c (DeclBasis bk) env'`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[installBasisKind; distinctness "sum"] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
  MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLINDREC_PC\n%!";;
let INSTALLINDREC_PC = prove
 (`!rest d env env1 env' pc.
     installIndRec d env rest env1 = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c d env'`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[installIndRec; distinctness "sum"];
   REPEAT GEN_TAC THEN REWRITE_TAC[installIndRec] THEN
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   MESON_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLINDREST_PC\n%!";;
let INSTALLINDREST_PC = prove
 (`!rest d env env1 env' pc.
     installIndRest d env rest env1 = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c d env'`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[installIndRest; injectivity "sum"; PAIR_EQ] THEN
   MESON_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[installIndRest] THEN
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"]) THEN
   MESON_TAC[INSTALLINDREC_PC]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLINDBLOCK_PC\n%!";;
let INSTALLINDBLOCK_PC = prove
 (`!blk d env env' pc.
     installIndBlock d blk env = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c d env'`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[installIndBlock; distinctness "sum"];
   REPEAT GEN_TAC THEN REWRITE_TAC[installIndBlock] THEN
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"]) THEN
   MESON_TAC[INSTALLINDREST_PC]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLDECLBODY_PC\n%!";;
let INSTALLDECLBODY_PC = prove
 (`!d env env' pc.
     installDeclBody d env = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c d env'`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclBody; distinctness "sum"] THENL
  [REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   MESON_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   MESON_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   MESON_TAC[];
   MESON_TAC[INSTALLBASISKIND_PC];
   MESON_TAC[INSTALLINDBLOCK_PC];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   MESON_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLSTEP_PC\n%!";;
let INSTALLSTEP_PC = prove
 (`!mode env d env' pc.
     installDeclStep mode env d = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c d env'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclStep] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"] THEN
  MESON_TAC[INSTALLDECLBODY_PC]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLRUN_CHECKDECLSPURE\n%!";;
let INSTALLRUN_CHECKDECLSPURE = prove
 (`!mode env ds envFinal pcs.
     InstallRun mode env ds envFinal pcs
     ==> !fuel. GroupChecked fuel mode pcs
         ==> checkDeclsPure_go fuel mode ds env = INR envFinal`,
  MATCH_MP_TAC INSTALLRUN_INDUCT THEN CONJ_TAC THENL
  [REWRITE_TAC[checkDeclsPure_go];
   REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
   REWRITE_TAC[GROUPCHECKED; MEM] THEN
   DISCH_TAC THEN REWRITE_TAC[checkDeclsPure_go] THEN
   MP_TAC (ISPECL [`mode:check_mode`; `env:kenv`; `d:kdeclaration`; `env':kenv`; `pc:pending_check`]
             INSTALLSTEP_PC) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_TAC `c:kname`) THEN
   SUBGOAL_THEN `checkPending fuel mode pc = NONE` MP_TAC THENL
   [ASM_MESON_TAC[];
    ASM_REWRITE_TAC[checkPending] THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
    ASM_REWRITE_TAC[sum_bind] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GROUPCHECKED] THEN ASM_MESON_TAC[]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKDECLS_IMPLIES_CHECKDECLSPURE\n%!";;
let CHECKDECLS_IMPLIES_CHECKDECLSPURE = prove
 (`!mode pins ds env.
     checkDecls mode pins ds = INR env
     ==> checkDeclsPure mode pins ds = INR env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CHECKDECLS_FULLYCHECKED; FULLYCHECKED; INSTALLEDENV; checkDeclsPure] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[INSTALLRUN_CHECKDECLSPURE]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKDECLS_SOUND\n%!";;
let CHECKDECLS_SOUND = prove
 (`!S mode pins ds env.
     SetTheory S /\ checkDecls mode pins ds = INR env
     ==> EnvModel S env`,
  MESON_TAC[CHECKDECLS_IMPLIES_CHECKDECLSPURE; CHECKDECLSPURE_SOUND]);;

(* ------------------------------------------------------------------------- *)
(* 8. Main Result 1: `MODEL_EXISTS`                                          *)
(*    Ported from ConLeche/MainTheorem.lean:L49 & Challenge.lean:L199        *)
(* ------------------------------------------------------------------------- *)

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MODEL_EXISTS\n%!";;
let MODEL_EXISTS = prove
 (`!S pins ds env.
     SetTheory S /\ checkDecls ModeVerified pins ds = INR env
     ==> Model S env`,
  MESON_TAC[CHECKDECLS_SOUND; MODEL_OF_ENVMODEL]);;

(* ------------------------------------------------------------------------- *)
(* 9. Consistency Corollaries and Theorem Membership Preservation            *)
(*    Ported from ConLeche/MainTheorem.lean & Verify/Cached/StreamThm.lean   *)
(* ------------------------------------------------------------------------- *)

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NO_CONSTANT_OF_FALSE\n%!";;
let NO_CONSTANT_OF_FALSE = prove
 (`!S env c.
     SetTheory S /\ Model S env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst falseName []
     ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODEL_DEF; MODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `cval:kname->(kname->num)->V` STRIP_ASSUME_TAC)
      STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `c:constant_info`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (MP_TAC o SPECL [`(\(n:kname). 0)`; `(\(i:num). st_empty S)`]) THEN
  DISCH_THEN (X_CHOOSE_THEN `vT:V` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `vT:V = st_empty S` SUBST_ALL_TAC THENL
  [ASM_MESON_TAC[];
   ASM_MESON_TAC[ST_NOT_MEM_EMPTY]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NO_CONSTANT_OF_EMPTY\n%!";;
let NO_CONSTANT_OF_EMPTY = prove
 (`!S env c.
     SetTheory S /\ EnvModel S env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst emptyName []
     ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_DEF] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `cval:kname->(kname->num)->V`) STRIP_ASSUME_TAC)) THEN
  MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                  `c:constant_info`; `(\(n:kname). 0)`; `(\(i:num). st_empty S)`] EM_MEM) THEN
  ASM_REWRITE_TAC[WellDenoted] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC) MP_TAC) THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                  `(\(n:kname). 0)`; `(\(i:num). st_empty S)`; `emptyName`; `[]:klevel list`; `ci:constant_info`]
            INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                  `ci:constant_info`; `Level_substFn (\n. 0) (cv_lparams (toConstantVal ci)) []`]
            EM_EMPTY_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_MESON_TAC[ST_NOT_MEM_EMPTY]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NO_PROOF_OF_FALSE_PURE\n%!";;
let NO_PROOF_OF_FALSE_PURE = prove
 (`!S pins ds env c.
     SetTheory S /\
     checkDeclsPure ModeVerified pins ds = INR env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst falseName []
     ==> F`,
  MESON_TAC[CHECKDECLSPURE_SOUND; MODEL_OF_ENVMODEL; NO_CONSTANT_OF_FALSE]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NO_PROOF_OF_EMPTY_PURE\n%!";;
let NO_PROOF_OF_EMPTY_PURE = prove
 (`!S pins ds env c.
     SetTheory S /\
     checkDeclsPure ModeVerified pins ds = INR env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst emptyName []
     ==> F`,
  MESON_TAC[CHECKDECLSPURE_SOUND; NO_CONSTANT_OF_EMPTY]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NO_PROOF_OF_FALSE_CACHED\n%!";;
let NO_PROOF_OF_FALSE_CACHED = prove
 (`!S pins ds env c.
     SetTheory S /\
     checkDecls ModeVerified pins ds = INR env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst falseName []
     ==> F`,
  MESON_TAC[MODEL_EXISTS; NO_CONSTANT_OF_FALSE]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NO_PROOF_OF_EMPTY_CACHED\n%!";;
let NO_PROOF_OF_EMPTY_CACHED = prove
 (`!S pins ds env c.
     SetTheory S /\
     checkDecls ModeVerified pins ds = INR env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst emptyName []
     ==> F`,
  MESON_TAC[CHECKDECLS_SOUND; NO_CONSTANT_OF_EMPTY]);;

(* Preservation of installed constants across InstallRun *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLBASISKIND_PRESERVES_MEM\n%!";;
let INSTALLBASISKIND_PRESERVES_MEM = prove
 (`!bk env env' pc ci.
     installBasisKind bk env = INR (env', pc) /\
     MEM ci (env_consts env)
     ==> MEM ci (env_consts env')`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[installBasisKind; distinctness "sum"] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[q_installedEnv; q_indEnv; q_liftEnv; q_mkEnv; q_formerEnv; e_installedEnv; e_reflEnv; e_eqEnv; z_falseInstalled; z_emptyInstalled; z_falseEnv; z_emptyEnv; n_installedEnv; n_succEnv; n_zeroEnv; n_natEnv; n_add; env_consts; MEM]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLINDREC_PRESERVES_MEM\n%!";;
let INSTALLINDREC_PRESERVES_MEM = prove
 (`!rest d env env1 env' pc ci.
     installIndRec d env rest env1 = INR (env', pc) /\
     MEM ci (env_consts env1)
     ==> MEM ci (env_consts env')`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[installIndRec; distinctness "sum"];
   REPEAT GEN_TAC THEN REWRITE_TAC[installIndRec] THEN
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
   ASM_REWRITE_TAC[env_consts; MEM]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLINDREST_PRESERVES_MEM\n%!";;
let INSTALLINDREST_PRESERVES_MEM = prove
 (`!rest d env env1 env' pc ci.
     installIndRest d env rest env1 = INR (env', pc) /\
     MEM ci (env_consts env1)
     ==> MEM ci (env_consts env')`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[installIndRest; injectivity "sum"; PAIR_EQ] THEN
   MESON_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[installIndRest] THEN
   COND_CASES_TAC THENL
   [MESON_TAC[INSTALLINDREC_PRESERVES_MEM];
    REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"]) THEN
    STRIP_TAC THEN MATCH_MP_TAC INSTALLINDREC_PRESERVES_MEM THEN
    MAP_EVERY EXISTS_TAC
      [`t:constant_info list`; `d:kdeclaration`; `env:kenv`;
       `MK_env (CONS h (env_consts env1)) (env_tables env1)`; `pc:pending_check`] THEN
    ASM_REWRITE_TAC[env_consts; MEM]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLINDBLOCK_PRESERVES_MEM\n%!";;
let INSTALLINDBLOCK_PRESERVES_MEM = prove
 (`!blk d env env' pc ci.
     installIndBlock d blk env = INR (env', pc) /\
     MEM ci (env_consts env)
     ==> MEM ci (env_consts env')`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[installIndBlock; distinctness "sum"];
   REPEAT GEN_TAC THEN REWRITE_TAC[installIndBlock] THEN
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"]) THEN
   STRIP_TAC THEN MATCH_MP_TAC INSTALLINDREST_PRESERVES_MEM THEN
   MAP_EVERY EXISTS_TAC
     [`t:constant_info list`; `d:kdeclaration`; `env:kenv`;
      `MK_env (CONS h (env_consts env)) (env_tables env)`; `pc:pending_check`] THEN
   ASM_REWRITE_TAC[env_consts; MEM]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLDECLBODY_PRESERVES_MEM\n%!";;
let INSTALLDECLBODY_PRESERVES_MEM = prove
 (`!d env env' pc ci.
     installDeclBody d env = INR (env', pc) /\
     MEM ci (env_consts env)
     ==> MEM ci (env_consts env')`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclBody; distinctness "sum"] THENL
  [REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
   ASM_REWRITE_TAC[env_consts; MEM];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
   ASM_REWRITE_TAC[env_consts; MEM];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
   ASM_REWRITE_TAC[env_consts; MEM];
   MESON_TAC[INSTALLBASISKIND_PRESERVES_MEM];
   MESON_TAC[INSTALLINDBLOCK_PRESERVES_MEM];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
   ASM_REWRITE_TAC[env_consts; MEM]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLSTEP_PRESERVES_MEM\n%!";;
let INSTALLSTEP_PRESERVES_MEM = prove
 (`!mode env d env' pc ci.
     installDeclStep mode env d = INR (env', pc) /\
     MEM ci (env_consts env)
     ==> MEM ci (env_consts env')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclStep] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"] THEN
  MESON_TAC[INSTALLDECLBODY_PRESERVES_MEM]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLSTEP_THM_MEM\n%!";;
let INSTALLSTEP_THM_MEM = prove
 (`!mode env cv val env' pc.
     installDeclStep mode env (DeclThm cv val) = INR (env', pc)
     ==> MEM (CIThm cv) (env_consts env')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclStep; installDeclBody] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
  DISCH_THEN (SUBST1_TAC o SYM o CONJUNCT1) THEN
  REWRITE_TAC[env_consts; MEM]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLRUN_MEM_AND_THM\n%!";;
let INSTALLRUN_MEM_AND_THM = prove
 (`!mode env ds envFinal pcs.
     InstallRun mode env ds envFinal pcs
     ==> (!ci. MEM ci (env_consts env) ==> MEM ci (env_consts envFinal)) /\
         (!cv val. MEM (DeclThm cv val) ds ==> MEM (CIThm cv) (env_consts envFinal))`,
  MATCH_MP_TAC INSTALLRUN_INDUCT THEN CONJ_TAC THENL
  [SIMP_TAC[MEM];
   REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[INSTALLSTEP_PRESERVES_MEM];
    ASM_MESON_TAC[MEM; INSTALLSTEP_THM_MEM]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLRUN_PRESERVES_MEM\n%!";;
let INSTALLRUN_PRESERVES_MEM = prove
 (`!mode env ds envFinal pcs ci.
     InstallRun mode env ds envFinal pcs /\ MEM ci (env_consts env)
     ==> MEM ci (env_consts envFinal)`,
  MESON_TAC[INSTALLRUN_MEM_AND_THM]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INSTALLRUN_THMDECL_CONST\n%!";;
let INSTALLRUN_THMDECL_CONST = prove
 (`!mode env ds envFinal pcs cv val.
     InstallRun mode env ds envFinal pcs /\ MEM (DeclThm cv val) ds
     ==> MEM (CIThm cv) (env_consts envFinal)`,
  MESON_TAC[INSTALLRUN_MEM_AND_THM]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] CHECKDECLS_THMDECL_CONST\n%!";;
let CHECKDECLS_THMDECL_CONST = prove
 (`!mode pins ds env cv val.
     checkDecls mode pins ds = INR env /\
     MEM (DeclThm cv val) ds
     ==> MEM (CIThm cv) (env_consts env)`,
  REWRITE_TAC[CHECKDECLS_FULLYCHECKED; FULLYCHECKED; INSTALLEDENV] THEN
  MESON_TAC[INSTALLRUN_THMDECL_CONST]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NO_FALSE_THEOREM_ACCEPTED\n%!";;
let NO_FALSE_THEOREM_ACCEPTED = prove
 (`!S pins ds env n ls v.
     SetTheory S /\
     MEM (DeclThm (MK_constant_val n ls (EConst falseName [])) v) ds
     ==> ~(checkDecls ModeVerified pins ds = INR env)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`ModeVerified`; `pins:nat_op_pin_set`; `ds:kdeclaration list`;
                  `env:kenv`; `MK_constant_val n ls (EConst falseName [])`; `v:kexpr`]
            CHECKDECLS_THMDECL_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `pins:nat_op_pin_set`; `ds:kdeclaration list`;
                  `env:kenv`; `CIThm (MK_constant_val n ls (EConst falseName []))`]
            NO_PROOF_OF_FALSE_CACHED) THEN
  ASM_REWRITE_TAC[toConstantVal; cv_type]);;


(* ------------------------------------------------------------------------- *)
(* 10. Direct-to-Expr NDJSON Export Parser & `jsonWithTheoremFalse` Template *)
(*     and Main Result 2: `NO_FALSE_DECLARATION`                             *)
(*     Ported from ConLeche/Frontend/ExportC.lean, Prepare.lean,             *)
(*     Accepts.lean, Verify/Frontend/FalseLines.lean, ApplyLine.lean,        *)
(*     FileFalse.lean, MainTheorem.lean:L113 & Challenge.lean:L221           *)
(* ------------------------------------------------------------------------- *)

let builtinPreludeDecls = new_definition
  `builtinPreludeDecls =
     [DeclBasis BasisFalse; DeclBasis BasisEmpty; DeclBasis BasisEq;
      DeclBasis BasisNat; DeclBasis BasisQuot]`;;

let builtinPreludeE = new_definition
  `builtinPreludeE : kernel_error + (kdeclaration list # nat_op_pin_set) =
     INR (builtinPreludeDecls, MK_pin_set 0 (ESort LZero) (ESort LZero))`;;

(* Exact UTF-8 / ASCII byte sequences of the lean4export JSON line templates *)
let tpl_in = new_definition
  `tpl_in = [123; 34; 105; 110; 34; 58]`;;

let tpl_strPre0 = new_definition
  `tpl_strPre0 =
     [44; 34; 115; 116; 114; 34; 58; 123; 34; 112; 114; 101; 34; 58; 48; 44;
      34; 115; 116; 114; 34; 58; 34]`;;

let tpl_quoteClose = new_definition
  `tpl_quoteClose = [34; 125; 125]`;;

let tpl_FalseClose = new_definition
  `tpl_FalseClose = [97; 108; 115; 101; 34; 125; 125]`;;

let tpl_strFalse = new_definition
  `tpl_strFalse = APPEND tpl_strPre0 (CONS 70 tpl_FalseClose)`;;

let tpl_ie = new_definition
  `tpl_ie = [123; 34; 105; 101; 34; 58]`;;

let tpl_constName = new_definition
  `tpl_constName =
     [44; 34; 99; 111; 110; 115; 116; 34; 58; 123; 34; 110; 97; 109; 101; 34; 58]`;;

let tpl_usNil = new_definition
  `tpl_usNil = [44; 34; 117; 115; 34; 58; 91; 93; 125; 125]`;;

let tpl_thmAll = new_definition
  `tpl_thmAll =
     [123; 34; 116; 104; 109; 34; 58; 123; 34; 97; 108; 108; 34; 58; 91]`;;

let tpl_lpsName = new_definition
  `tpl_lpsName =
     [93; 44; 34; 108; 101; 118; 101; 108; 80; 97; 114; 97; 109; 115; 34; 58;
      91; 93; 44; 34; 110; 97; 109; 101; 34; 58]`;;

let tpl_type = new_definition
  `tpl_type = [44; 34; 116; 121; 112; 101; 34; 58]`;;

let tpl_value = new_definition
  `tpl_value = [44; 34; 118; 97; 108; 117; 101; 34; 58]`;;

let tpl_close = new_definition
  `tpl_close = [125; 125]`;;

(* Multi-digit decimal ASCII rendering (natToAscii) and parsing (parseNat) *)
let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ADD_SUB_SAME_LEFT\n%!";;
let ADD_SUB_SAME_LEFT = prove
 (`!m n. (m + n) - m = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; SUB_0; SUB_SUC]);;

let isDigit = new_definition
  `isDigit (b : num) <=> 48 <= b /\ b <= 57`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ISDIGIT_48_ADD\n%!";;
let ISDIGIT_48_ADD = prove
 (`!d. d <= 9 ==> isDigit (48 + d)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[isDigit; LE_ADD] THEN
  SUBGOAL_THEN `57 = 48 + 9` SUBST1_TAC THENL
  [REWRITE_TAC[ARITH];
   ASM_REWRITE_TAC[LE_ADD_LCANCEL]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ISDIGIT_NE_10\n%!";;
let ISDIGIT_NE_10 = prove
 (`!b. isDigit b ==> ~(b = 10)`,
  GEN_TAC THEN REWRITE_TAC[isDigit] THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `48 <= 10` THEN REWRITE_TAC[ARITH]);;

let incRevDigits = new_recursive_definition list_RECURSION
  `(incRevDigits ([] : num list) = [1]) /\
   (!d rest. incRevDigits (CONS d rest) =
      if d = 9 then CONS 0 (incRevDigits rest)
      else CONS (SUC d) rest)`;;

let toRevDigits = new_recursive_definition num_RECURSION
  `(toRevDigits 0 = [0]) /\
   (!n. toRevDigits (SUC n) = incRevDigits (toRevDigits n))`;;

let natToAscii = new_definition
  `natToAscii n = MAP (\d. 48 + d) (REVERSE (toRevDigits n))`;;

let digitsVal_go = new_recursive_definition list_RECURSION
  `(!acc. digitsVal_go acc ([] : num list) = acc) /\
   (!acc d rest. digitsVal_go acc (CONS d rest) =
      digitsVal_go (acc * 10 + (d - 48)) rest)`;;

let digitsVal = new_definition
  `digitsVal ds = digitsVal_go 0 ds`;;

let takeDigits = new_recursive_definition list_RECURSION
  `(takeDigits ([] : num list) = (([] : num list), ([] : num list))) /\
   (!b rest. takeDigits (CONS b rest) =
      if isDigit b then
        CONS b (FST (takeDigits rest)), SND (takeDigits rest)
      else ([], CONS b rest))`;;

let parseNat = new_definition
  `parseNat bs =
     if FST (takeDigits bs) = [] then NONE
     else SOME (digitsVal (FST (takeDigits bs)), SND (takeDigits bs))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DIGITSVAL_GO_APPEND\n%!";;
let DIGITSVAL_GO_APPEND = prove
 (`!ds1 ds2 acc.
     digitsVal_go acc (APPEND ds1 ds2) =
     digitsVal_go (digitsVal_go acc ds1) ds2`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; digitsVal_go]);;

let revDigitsVal = new_recursive_definition list_RECURSION
  `(revDigitsVal ([] : num list) = 0) /\
   (!d rest. revDigitsVal (CONS d rest) = revDigitsVal rest * 10 + d)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SUC_MULT_10\n%!";;
let SUC_MULT_10 = prove
 (`!m. SUC m * 10 = SUC (m * 10 + 9)`,
  GEN_TAC THEN
  SUBGOAL_THEN `10 = SUC 9` (fun th -> GEN_REWRITE_TAC LAND_CONV [MULT_CLAUSES] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
  [REWRITE_TAC[ARITH];
   REWRITE_TAC[ADD_CLAUSES; ADD_ASSOC]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] REVDIGITSVAL_INC\n%!";;
let REVDIGITSVAL_INC = prove
 (`!ds. revDigitsVal (incRevDigits ds) = SUC (revDigitsVal ds)`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[incRevDigits; revDigitsVal; MULT_CLAUSES; ADD_CLAUSES; ARITH];
   REWRITE_TAC[incRevDigits] THEN COND_CASES_TAC THEN
   ASM_REWRITE_TAC[revDigitsVal; ADD_CLAUSES; SUC_MULT_10]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] REVDIGITSVAL_TOREVDIGITS\n%!";;
let REVDIGITSVAL_TOREVDIGITS = prove
 (`!n. revDigitsVal (toRevDigits n) = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[toRevDigits; revDigitsVal; MULT_CLAUSES; ADD_CLAUSES; REVDIGITSVAL_INC]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DIGITSVAL_MAP_REVERSE\n%!";;
let DIGITSVAL_MAP_REVERSE = prove
 (`!ds. digitsVal (MAP (\d. 48 + d) (REVERSE ds)) = revDigitsVal ds`,
  REWRITE_TAC[digitsVal] THEN LIST_INDUCT_TAC THENL
  [REWRITE_TAC[REVERSE; MAP; digitsVal_go; revDigitsVal];
   REWRITE_TAC[REVERSE; MAP_APPEND; MAP; DIGITSVAL_GO_APPEND] THEN
   ASM_REWRITE_TAC[digitsVal_go; ADD_SUB_SAME_LEFT; revDigitsVal]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] DIGITSVAL_NATTOASCII\n%!";;
let DIGITSVAL_NATTOASCII = prove
 (`!n. digitsVal (natToAscii n) = n`,
  REWRITE_TAC[natToAscii; DIGITSVAL_MAP_REVERSE; REVDIGITSVAL_TOREVDIGITS]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] INCREVDIGITS_NONEMPTY\n%!";;
let INCREVDIGITS_NONEMPTY = prove
 (`!ds. ~(incRevDigits ds = [])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[incRevDigits; NOT_CONS_NIL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_CONS_NIL]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] TOREVDIGITS_NONEMPTY\n%!";;
let TOREVDIGITS_NONEMPTY = prove
 (`!n. ~(toRevDigits n = [])`,
  INDUCT_TAC THEN REWRITE_TAC[toRevDigits; NOT_CONS_NIL; INCREVDIGITS_NONEMPTY]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] REVERSE_EQ_NIL\n%!";;
let REVERSE_EQ_NIL = prove
 (`!l:('a)list. REVERSE l = [] <=> l = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[REVERSE; APPEND_EQ_NIL; NOT_CONS_NIL]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NATTOASCII_NONEMPTY\n%!";;
let NATTOASCII_NONEMPTY = prove
 (`!n. ~(natToAscii n = [])`,
  REWRITE_TAC[natToAscii; MAP_EQ_NIL; REVERSE_EQ_NIL; TOREVDIGITS_NONEMPTY]);;

let allLe9 = new_recursive_definition list_RECURSION
  `(allLe9 ([] : num list) <=> T) /\
   (!d rest. allLe9 (CONS d rest) <=> d <= 9 /\ allLe9 rest)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] LE_9_SUC\n%!";;
let LE_9_SUC = prove
 (`!d. d <= 9 /\ ~(d = 9) ==> SUC d <= 9`,
  GEN_TAC THEN REWRITE_TAC[LE_LT; LE_SUC_LT] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ALLLE9_INC\n%!";;
let ALLLE9_INC = prove
 (`!ds. allLe9 ds ==> allLe9 (incRevDigits ds)`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[incRevDigits; allLe9; ARITH];
   REWRITE_TAC[incRevDigits; allLe9] THEN STRIP_TAC THEN
   COND_CASES_TAC THEN ASM_SIMP_TAC[allLe9; LE_0; LE_9_SUC]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ALLLE9_TOREVDIGITS\n%!";;
let ALLLE9_TOREVDIGITS = prove
 (`!n. allLe9 (toRevDigits n)`,
  INDUCT_TAC THEN REWRITE_TAC[toRevDigits; allLe9; LE_0] THEN
  ASM_SIMP_TAC[ALLLE9_INC]);;

let allDigits = new_recursive_definition list_RECURSION
  `(allDigits ([] : num list) <=> T) /\
   (!b rest. allDigits (CONS b rest) <=> isDigit b /\ allDigits rest)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ALLDIGITS_APPEND\n%!";;
let ALLDIGITS_APPEND = prove
 (`!l1 l2. allDigits (APPEND l1 l2) <=> allDigits l1 /\ allDigits l2`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; allDigits; CONJ_ACI]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ALLDIGITS_MAP_REVERSE\n%!";;
let ALLDIGITS_MAP_REVERSE = prove
 (`!ds. allLe9 ds ==> allDigits (MAP (\d. 48 + d) (REVERSE ds))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[allLe9; REVERSE; MAP; allDigits] THEN
  STRIP_TAC THEN REWRITE_TAC[MAP_APPEND; ALLDIGITS_APPEND; MAP; allDigits] THEN
  ASM_SIMP_TAC[ISDIGIT_48_ADD]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ALLDIGITS_NATTOASCII\n%!";;
let ALLDIGITS_NATTOASCII = prove
 (`!n. allDigits (natToAscii n)`,
  GEN_TAC THEN REWRITE_TAC[natToAscii] THEN
  MATCH_MP_TAC ALLDIGITS_MAP_REVERSE THEN REWRITE_TAC[ALLLE9_TOREVDIGITS]);;

let startsWithNonDigit = new_recursive_definition list_RECURSION
  `(startsWithNonDigit ([] : num list) <=> F) /\
   (!c rem. startsWithNonDigit (CONS c rem) <=> ~(isDigit c))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STARTSWITHNONDIGIT_APPEND\n%!";;
let STARTSWITHNONDIGIT_APPEND = prove
 (`!l1 l2. startsWithNonDigit l1 ==> startsWithNonDigit (APPEND l1 l2)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[startsWithNonDigit; APPEND]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] TAKEDIGITS_STARTSWITHNONDIGIT\n%!";;
let TAKEDIGITS_STARTSWITHNONDIGIT = prove
 (`!ds tail.
     allDigits ds /\ startsWithNonDigit tail
     ==> takeDigits (APPEND ds tail) = (ds, tail)`,
  LIST_INDUCT_TAC THENL
  [LIST_INDUCT_TAC THEN REWRITE_TAC[startsWithNonDigit; APPEND; takeDigits] THEN SIMP_TAC[];
   GEN_TAC THEN REWRITE_TAC[allDigits; APPEND; takeDigits] THEN
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FST; SND]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] PARSENAT_NON_DIGIT\n%!";;
let PARSENAT_NON_DIGIT = prove
 (`!c rem. ~(isDigit c) ==> parseNat (CONS c rem) = NONE`,
  SIMP_TAC[parseNat; takeDigits; FST]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NOT_ISDIGIT_DELIMS\n%!";;
let NOT_ISDIGIT_DELIMS = prove
 (`~(isDigit 34) /\ ~(isDigit 44) /\ ~(isDigit 70) /\ ~(isDigit 93) /\ ~(isDigit 125)`,
  REWRITE_TAC[isDigit; ARITH]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STARTSWITHNONDIGIT_TPLS\n%!";;
let STARTSWITHNONDIGIT_TPLS = prove
 (`startsWithNonDigit tpl_strPre0 /\
   startsWithNonDigit tpl_strFalse /\
   startsWithNonDigit tpl_quoteClose /\
   startsWithNonDigit tpl_constName /\
   startsWithNonDigit tpl_usNil /\
   startsWithNonDigit tpl_lpsName /\
   startsWithNonDigit tpl_type /\
   startsWithNonDigit tpl_value /\
   startsWithNonDigit tpl_close`,
  REWRITE_TAC[tpl_strFalse; tpl_strPre0; tpl_quoteClose; tpl_constName;
              tpl_usNil; tpl_lpsName; tpl_type; tpl_value; tpl_close;
              APPEND; startsWithNonDigit; NOT_ISDIGIT_DELIMS]);;

(* The four lean4export JSON template lines of ConLeche/Accepts.lean *)
let line_nameFalse = new_definition
  `line_nameFalse (i : num) =
     APPEND tpl_in (APPEND (natToAscii i) tpl_strFalse)`;;

let line_constFalse = new_definition
  `line_constFalse (j : num) (i : num) =
     APPEND tpl_ie
       (APPEND (natToAscii j)
         (APPEND tpl_constName
           (APPEND (natToAscii i) tpl_usNil)))`;;

let line_nameThm = new_definition
  `line_nameThm (k : num) (nameId : num) =
     APPEND tpl_in
       (APPEND (natToAscii k)
         (APPEND tpl_strPre0
           (APPEND (natToAscii nameId) tpl_quoteClose)))`;;

let line_thm = new_definition
  `line_thm (k : num) (j : num) (v : num) =
     APPEND tpl_thmAll
       (APPEND (natToAscii k)
         (APPEND tpl_lpsName
           (APPEND (natToAscii k)
             (APPEND tpl_type
               (APPEND (natToAscii j)
                 (APPEND tpl_value
                   (APPEND (natToAscii v) tpl_close)))))))`;;

(* Byte-prefix matcher for JSON line scanning *)
let stripPrefix_head = new_recursive_definition list_RECURSION
  `(!x:num. !rest. stripPrefix_head ([] : num list) x rest = (NONE : (num list) option)) /\
   (!y bs' x rest.
      stripPrefix_head (CONS y bs') x rest =
      if x = y then rest bs' else NONE)`;;

let stripPrefix = new_recursive_definition list_RECURSION
  `(!bs:num list. stripPrefix ([] : num list) bs = SOME bs) /\
   (!x pfx' bs. stripPrefix (CONS x pfx') bs = stripPrefix_head bs x (stripPrefix pfx'))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STRIPPREFIX_APPEND\n%!";;
let STRIPPREFIX_APPEND = prove
 (`!pfx rest. stripPrefix pfx (APPEND pfx rest) = SOME rest`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[stripPrefix; stripPrefix_head; APPEND]);;

let stripPrefixNat = new_definition
  `stripPrefixNat pfx bs =
     if is_some (stripPrefix pfx bs)
     then parseNat (dest_some (stripPrefix pfx bs))
     else NONE`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STRIPPREFIXNAT_APPEND\n%!";;
let STRIPPREFIXNAT_APPEND = prove
 (`!pfx n tail.
     startsWithNonDigit tail
     ==> stripPrefixNat pfx (APPEND pfx (APPEND (natToAscii n) tail)) =
         SOME (n, tail)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[stripPrefixNat; STRIPPREFIX_APPEND; is_some; dest_some; parseNat] THEN
  MP_TAC (SPECL [`natToAscii n`; `tail:num list`] TAKEDIGITS_STARTSWITHNONDIGIT) THEN
  ASM_REWRITE_TAC[ALLDIGITS_NATTOASCII] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FST; SND; NATTOASCII_NONEMPTY; DIGITSVAL_NATTOASCII]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STRIPPREFIXNAT_STRPRE0_STRFALSE\n%!";;
let STRIPPREFIXNAT_STRPRE0_STRFALSE = prove
 (`stripPrefixNat tpl_strPre0 tpl_strFalse = NONE`,
  REWRITE_TAC[tpl_strFalse; stripPrefixNat; STRIPPREFIX_APPEND; is_some; dest_some] THEN
  SIMP_TAC[PARSENAT_NON_DIGIT; NOT_ISDIGIT_DELIMS]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STRIPPREFIXNAT_IN_IE_NONE\n%!";;
let STRIPPREFIXNAT_IN_IE_NONE = prove
 (`!rest. stripPrefixNat tpl_in (APPEND tpl_ie rest) = NONE`,
  REWRITE_TAC[stripPrefixNat; tpl_in; tpl_ie; APPEND;
              stripPrefix; stripPrefix_head; ARITH_EQ; is_some]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STRIPPREFIXNAT_IN_THMALL_NONE\n%!";;
let STRIPPREFIXNAT_IN_THMALL_NONE = prove
 (`!rest. stripPrefixNat tpl_in (APPEND tpl_thmAll rest) = NONE`,
  REWRITE_TAC[stripPrefixNat; tpl_in; tpl_thmAll; APPEND;
              stripPrefix; stripPrefix_head; ARITH_EQ; is_some]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] STRIPPREFIXNAT_IE_THMALL_NONE\n%!";;
let STRIPPREFIXNAT_IE_THMALL_NONE = prove
 (`!rest. stripPrefixNat tpl_ie (APPEND tpl_thmAll rest) = NONE`,
  REWRITE_TAC[stripPrefixNat; tpl_ie; tpl_thmAll; APPEND;
              stripPrefix; stripPrefix_head; ARITH_EQ; is_some]);;

(* Scanned syntax records for a lean4export JSON line (LineRec in ExportC.lean) *)
let expr_rec_INDUCT, expr_rec_RECURSION = define_type
  "expr_rec = ERBVar num
            | ERSort num
            | ERConst num (num list)
            | ERApp num num
            | ERLam num num
            | ERForall num num
            | ERLet num num num
            | ERProj num num num
            | ERNatVal num
            | ERStrVal (num list)";;

let decl_rec_INDUCT, decl_rec_RECURSION = define_type
  "decl_rec = DRAxiom num (num list) num
            | DRDefn num (num list) num num reducibility_hint
            | DRThm num num num
            | DROpaque num (num list) num num
            | DRQuot num
            | DRInd num";;

let line_rec_INDUCT, line_rec_RECURSION = define_type
  "line_rec = LRHeader
            | LRBlank
            | LRNameStr num num (num list)
            | LRNameNum num num num
            | LRLevelSucc num num
            | LRLevelMax num num num
            | LRLevelIMax num num num
            | LRLevelParam num num
            | LRExpr num expr_rec
            | LRDecl decl_rec";;

let scanLine = new_definition
  `scanLine (line : num list) : kernel_error + line_rec =
     if is_some (stripPrefixNat tpl_in line) then
       let i = FST (dest_some (stripPrefixNat tpl_in line)) in
       let rest1 = SND (dest_some (stripPrefixNat tpl_in line)) in
       if is_some (stripPrefixNat tpl_strPre0 rest1) then
         let nameId = FST (dest_some (stripPrefixNat tpl_strPre0 rest1)) in
         let rest2 = SND (dest_some (stripPrefixNat tpl_strPre0 rest1)) in
         if rest2 = tpl_quoteClose then
           INR (LRNameStr i 0 (FST (takeDigits (dest_some (stripPrefix tpl_strPre0 rest1)))))
         else INL ErrParseError
       else if rest1 = tpl_strFalse then
         INR (LRNameStr i 0 [70; 97; 108; 115; 101])
       else INL ErrParseError
     else if is_some (stripPrefixNat tpl_ie line) then
       let j = FST (dest_some (stripPrefixNat tpl_ie line)) in
       let rest1 = SND (dest_some (stripPrefixNat tpl_ie line)) in
       if is_some (stripPrefixNat tpl_constName rest1) then
         let i = FST (dest_some (stripPrefixNat tpl_constName rest1)) in
         let rest2 = SND (dest_some (stripPrefixNat tpl_constName rest1)) in
         if rest2 = tpl_usNil then
           INR (LRExpr j (ERConst i []))
         else INL ErrParseError
       else INL ErrParseError
     else if is_some (stripPrefixNat tpl_thmAll line) then
       let k1 = FST (dest_some (stripPrefixNat tpl_thmAll line)) in
       let rest1 = SND (dest_some (stripPrefixNat tpl_thmAll line)) in
       if is_some (stripPrefixNat tpl_lpsName rest1) then
         let k2 = FST (dest_some (stripPrefixNat tpl_lpsName rest1)) in
         let rest2 = SND (dest_some (stripPrefixNat tpl_lpsName rest1)) in
         if k1 = k2 /\ is_some (stripPrefixNat tpl_type rest2) then
           let j = FST (dest_some (stripPrefixNat tpl_type rest2)) in
           let rest3 = SND (dest_some (stripPrefixNat tpl_type rest2)) in
           if is_some (stripPrefixNat tpl_value rest3) then
             let v = FST (dest_some (stripPrefixNat tpl_value rest3)) in
             let rest4 = SND (dest_some (stripPrefixNat tpl_value rest3)) in
             if rest4 = tpl_close then
               INR (LRDecl (DRThm k1 j v))
             else INL ErrParseError
           else INL ErrParseError
         else INL ErrParseError
       else INL ErrParseError
     else if line = [] then INR LRBlank
     else INL ErrParseError`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SCANLINE_NAMEFALSE\n%!";;
let SCANLINE_NAMEFALSE = prove
 (`!i. scanLine (line_nameFalse i) = INR (LRNameStr i 0 [70; 97; 108; 115; 101])`,
  GEN_TAC THEN REWRITE_TAC[line_nameFalse; scanLine] THEN
  SIMP_TAC[STRIPPREFIXNAT_APPEND; STARTSWITHNONDIGIT_TPLS;
           STRIPPREFIXNAT_STRPRE0_STRFALSE; is_some; dest_some;
           FST; SND; LET_DEF; LET_END_DEF]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SCANLINE_NAMETHM\n%!";;
let SCANLINE_NAMETHM = prove
 (`!k nameId. scanLine (line_nameThm k nameId) = INR (LRNameStr k 0 (natToAscii nameId))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[line_nameThm; scanLine] THEN
  SIMP_TAC[STRIPPREFIXNAT_APPEND; STARTSWITHNONDIGIT_APPEND;
           STARTSWITHNONDIGIT_TPLS; STRIPPREFIX_APPEND;
           TAKEDIGITS_STARTSWITHNONDIGIT; ALLDIGITS_NATTOASCII; is_some; dest_some;
           FST; SND; LET_DEF; LET_END_DEF]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SCANLINE_CONSTFALSE\n%!";;
let SCANLINE_CONSTFALSE = prove
 (`!j i. scanLine (line_constFalse j i) = INR (LRExpr j (ERConst i []))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[line_constFalse; scanLine; STRIPPREFIXNAT_IN_IE_NONE] THEN
  SIMP_TAC[STRIPPREFIXNAT_APPEND; STARTSWITHNONDIGIT_APPEND;
           STARTSWITHNONDIGIT_TPLS; is_some; dest_some;
           FST; SND; LET_DEF; LET_END_DEF]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SCANLINE_THM\n%!";;
let SCANLINE_THM = prove
 (`!k j v. scanLine (line_thm k j v) = INR (LRDecl (DRThm k j v))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[line_thm; scanLine; STRIPPREFIXNAT_IN_THMALL_NONE;
              STRIPPREFIXNAT_IE_THMALL_NONE] THEN
  SIMP_TAC[STRIPPREFIXNAT_APPEND; STARTSWITHNONDIGIT_APPEND;
           STARTSWITHNONDIGIT_TPLS; is_some; dest_some;
           FST; SND; LET_DEF; LET_END_DEF]);;

(* Direct parse state StateD with single-assignment index tables *)
let table_get = new_recursive_definition list_RECURSION
  `(!idx:num. table_get ([] : (num # 'a) list) idx = (NONE : 'a option)) /\
   (!p rest idx.
      table_get (CONS p rest) idx =
      if FST p = idx then SOME (SND p) else table_get rest idx)`;;

let table_bound = new_definition
  `table_bound (tbl : (num # 'a) list) (idx : num) <=> is_some (table_get tbl idx)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] TABLE_GET_INSERT_SAME\n%!";;
let TABLE_GET_INSERT_SAME = prove
 (`!tbl idx (v:'a). table_get (CONS (idx, v) tbl) idx = SOME v`,
  REWRITE_TAC[table_get; FST; SND]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] TABLE_GET_INSERT_KEEP\n%!";;
let TABLE_GET_INSERT_KEEP = prove
 (`!tbl idx i (v:'a) (w:'a).
     ~(table_bound tbl idx) /\ table_get tbl i = SOME w
     ==> table_get (CONS (idx, v) tbl) i = SOME w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[table_bound; table_get; FST; SND] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(is_some (table_get tbl (i:num) : 'a option))` THEN
  ASM_REWRITE_TAC[is_some]);;

let table_get_list = new_recursive_definition list_RECURSION
  `(!tbl:(num # 'a) list. table_get_list tbl ([] : num list) = SOME ([] : 'a list)) /\
   (!tbl idx rest.
      table_get_list tbl (CONS idx rest) =
      if is_some (table_get tbl idx) /\ is_some (table_get_list tbl rest)
      then SOME (CONS (dest_some (table_get tbl idx)) (dest_some (table_get_list tbl rest)))
      else NONE)`;;

let state_d_INDUCT, state_d_RECURSION = define_type
  "state_d = MK_state_d ((num # kname) list)
                        ((num # klevel) list)
                        ((num # kexpr) list)
                        (kdeclaration list)";;

let st_names = new_recursive_definition state_d_RECURSION
  `!ns ls es ds. st_names (MK_state_d ns ls es ds) = ns`;;
let st_levels = new_recursive_definition state_d_RECURSION
  `!ns ls es ds. st_levels (MK_state_d ns ls es ds) = ls`;;
let st_exprs = new_recursive_definition state_d_RECURSION
  `!ns ls es ds. st_exprs (MK_state_d ns ls es ds) = es`;;
let st_decls = new_recursive_definition state_d_RECURSION
  `!ns ls es ds. st_decls (MK_state_d ns ls es ds) = ds`;;

let STATED_INIT = new_definition
  `StateD_init = MK_state_d [(0, NAnon)] [(0, LZero)] [] []`;;

let applyExprRec = new_recursive_definition expr_rec_RECURSION
  `(!st j i.
      applyExprRec (ERBVar i) j (st : state_d) : kernel_error + state_d =
      if table_bound (st_exprs st) j then INL ErrParseError
      else INR (MK_state_d (st_names st) (st_levels st)
                  (CONS (j, EBVar i) (st_exprs st)) (st_decls st))) /\
   (!st j u.
      applyExprRec (ERSort u) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else if is_some (table_get (st_levels st) u) then
        INR (MK_state_d (st_names st) (st_levels st)
              (CONS (j, ESort (dest_some (table_get (st_levels st) u))) (st_exprs st))
              (st_decls st))
      else INL ErrParseError) /\
   (!st j i us.
      applyExprRec (ERConst i us) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else if is_some (table_get (st_names st) i) /\
              is_some (table_get_list (st_levels st) us) then
        INR (MK_state_d (st_names st) (st_levels st)
              (CONS (j, EConst (dest_some (table_get (st_names st) i))
                          (dest_some (table_get_list (st_levels st) us)))
                    (st_exprs st))
              (st_decls st))
      else INL ErrParseError) /\
   (!st j fn arg.
      applyExprRec (ERApp fn arg) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else if is_some (table_get (st_exprs st) fn) /\
              is_some (table_get (st_exprs st) arg) then
        INR (MK_state_d (st_names st) (st_levels st)
              (CONS (j, EApp (dest_some (table_get (st_exprs st) fn))
                             (dest_some (table_get (st_exprs st) arg)))
                    (st_exprs st))
              (st_decls st))
      else INL ErrParseError) /\
   (!st j dom body.
      applyExprRec (ERLam dom body) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else if is_some (table_get (st_exprs st) dom) /\
              is_some (table_get (st_exprs st) body) then
        INR (MK_state_d (st_names st) (st_levels st)
              (CONS (j, ELam (dest_some (table_get (st_exprs st) dom))
                             (dest_some (table_get (st_exprs st) body)))
                    (st_exprs st))
              (st_decls st))
      else INL ErrParseError) /\
   (!st j dom body.
      applyExprRec (ERForall dom body) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else if is_some (table_get (st_exprs st) dom) /\
              is_some (table_get (st_exprs st) body) then
        INR (MK_state_d (st_names st) (st_levels st)
              (CONS (j, EForall (dest_some (table_get (st_exprs st) dom))
                                (dest_some (table_get (st_exprs st) body)))
                    (st_exprs st))
              (st_decls st))
      else INL ErrParseError) /\
   (!st j ty val body.
      applyExprRec (ERLet ty val body) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else if is_some (table_get (st_exprs st) ty) /\
              is_some (table_get (st_exprs st) val) /\
              is_some (table_get (st_exprs st) body) then
        INR (MK_state_d (st_names st) (st_levels st)
              (CONS (j, ELet (dest_some (table_get (st_exprs st) ty))
                             (dest_some (table_get (st_exprs st) val))
                             (dest_some (table_get (st_exprs st) body)))
                    (st_exprs st))
              (st_decls st))
      else INL ErrParseError) /\
   (!st j tn idx sub.
      applyExprRec (ERProj tn idx sub) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else if is_some (table_get (st_names st) tn) /\
              is_some (table_get (st_exprs st) sub) then
        INR (MK_state_d (st_names st) (st_levels st)
              (CONS (j, EProj (dest_some (table_get (st_names st) tn)) idx
                              (dest_some (table_get (st_exprs st) sub)))
                    (st_exprs st))
              (st_decls st))
      else INL ErrParseError) /\
   (!st j n.
      applyExprRec (ERNatVal n) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else INR (MK_state_d (st_names st) (st_levels st)
                  (CONS (j, ELit (LitNat n)) (st_exprs st)) (st_decls st))) /\
   (!st j s.
      applyExprRec (ERStrVal s) j st =
      if table_bound (st_exprs st) j then INL ErrParseError
      else INR (MK_state_d (st_names st) (st_levels st)
                  (CONS (j, ELit (LitStr s)) (st_exprs st)) (st_decls st)))`;;

let applyDeclRec = new_recursive_definition decl_rec_RECURSION
  `(!st k lps j.
      applyDeclRec (DRAxiom k lps j) (st : state_d) : kernel_error + state_d =
      if is_some (table_get (st_names st) k) /\
         is_some (table_get_list (st_names st) lps) /\
         is_some (table_get (st_exprs st) j) then
        INR (MK_state_d (st_names st) (st_levels st) (st_exprs st)
              (APPEND (st_decls st)
                [DeclAxiom (MK_constant_val (dest_some (table_get (st_names st) k))
                              (dest_some (table_get_list (st_names st) lps))
                              (dest_some (table_get (st_exprs st) j)))]))
      else INL ErrParseError) /\
   (!st k lps j v h.
      applyDeclRec (DRDefn k lps j v h) st =
      if is_some (table_get (st_names st) k) /\
         is_some (table_get_list (st_names st) lps) /\
         is_some (table_get (st_exprs st) j) /\
         is_some (table_get (st_exprs st) v) then
        INR (MK_state_d (st_names st) (st_levels st) (st_exprs st)
              (APPEND (st_decls st)
                [DeclDefn (MK_constant_val (dest_some (table_get (st_names st) k))
                             (dest_some (table_get_list (st_names st) lps))
                             (dest_some (table_get (st_exprs st) j)))
                          (dest_some (table_get (st_exprs st) v)) h]))
      else INL ErrParseError) /\
   (!st k j v.
      applyDeclRec (DRThm k j v) st =
      if is_some (table_get (st_names st) k) /\
         is_some (table_get (st_exprs st) j) /\
         is_some (table_get (st_exprs st) v) then
        INR (MK_state_d (st_names st) (st_levels st) (st_exprs st)
              (APPEND (st_decls st)
                [DeclThm (MK_constant_val (dest_some (table_get (st_names st) k)) []
                           (dest_some (table_get (st_exprs st) j)))
                         (dest_some (table_get (st_exprs st) v))]))
      else INL ErrParseError) /\
   (!st k lps j v.
      applyDeclRec (DROpaque k lps j v) st =
      if is_some (table_get (st_names st) k) /\
         is_some (table_get_list (st_names st) lps) /\
         is_some (table_get (st_exprs st) j) /\
         is_some (table_get (st_exprs st) v) then
        INR (MK_state_d (st_names st) (st_levels st) (st_exprs st)
              (APPEND (st_decls st)
                [DeclOpaque (MK_constant_val (dest_some (table_get (st_names st) k))
                               (dest_some (table_get_list (st_names st) lps))
                               (dest_some (table_get (st_exprs st) j)))
                            (dest_some (table_get (st_exprs st) v))]))
      else INL ErrParseError) /\
   (!st q.
      applyDeclRec (DRQuot q) st =
      INR (MK_state_d (st_names st) (st_levels st) (st_exprs st)
            (APPEND (st_decls st) [DeclBasis BasisQuot]))) /\
   (!st k.
      applyDeclRec (DRInd k) st =
      if is_some (table_get (st_names st) k) then
        INR (MK_state_d (st_names st) (st_levels st) (st_exprs st)
              (APPEND (st_decls st)
                [DeclInd [CIInd (MK_constant_val (dest_some (table_get (st_names st) k)) []
                                   (ESort LZero))] 0]))
      else INL ErrParseError)`;;

let applyLine = new_recursive_definition line_rec_RECURSION
  `(!st. applyLine LRHeader (st : state_d) : kernel_error + state_d = INR st) /\
   (!st. applyLine LRBlank st = INR st) /\
   (!st i pre s.
      applyLine (LRNameStr i pre s) st =
      if table_bound (st_names st) i then INL ErrParseError
      else if is_some (table_get (st_names st) pre) then
        INR (MK_state_d
              (CONS (i, NStr (dest_some (table_get (st_names st) pre)) s) (st_names st))
              (st_levels st) (st_exprs st) (st_decls st))
      else INL ErrParseError) /\
   (!st i pre k.
      applyLine (LRNameNum i pre k) st =
      if table_bound (st_names st) i then INL ErrParseError
      else if is_some (table_get (st_names st) pre) then
        INR (MK_state_d
              (CONS (i, NNum (dest_some (table_get (st_names st) pre)) k) (st_names st))
              (st_levels st) (st_exprs st) (st_decls st))
      else INL ErrParseError) /\
   (!st u l.
      applyLine (LRLevelSucc u l) st =
      if table_bound (st_levels st) u then INL ErrParseError
      else if is_some (table_get (st_levels st) l) then
        INR (MK_state_d (st_names st)
              (CONS (u, LSucc (dest_some (table_get (st_levels st) l))) (st_levels st))
              (st_exprs st) (st_decls st))
      else INL ErrParseError) /\
   (!st u l1 l2.
      applyLine (LRLevelMax u l1 l2) st =
      if table_bound (st_levels st) u then INL ErrParseError
      else if is_some (table_get (st_levels st) l1) /\
              is_some (table_get (st_levels st) l2) then
        INR (MK_state_d (st_names st)
              (CONS (u, LMax (dest_some (table_get (st_levels st) l1))
                             (dest_some (table_get (st_levels st) l2)))
                    (st_levels st))
              (st_exprs st) (st_decls st))
      else INL ErrParseError) /\
   (!st u l1 l2.
      applyLine (LRLevelIMax u l1 l2) st =
      if table_bound (st_levels st) u then INL ErrParseError
      else if is_some (table_get (st_levels st) l1) /\
              is_some (table_get (st_levels st) l2) then
        INR (MK_state_d (st_names st)
              (CONS (u, LIMax (dest_some (table_get (st_levels st) l1))
                              (dest_some (table_get (st_levels st) l2)))
                    (st_levels st))
              (st_exprs st) (st_decls st))
      else INL ErrParseError) /\
   (!st u n.
      applyLine (LRLevelParam u n) st =
      if table_bound (st_levels st) u then INL ErrParseError
      else if is_some (table_get (st_names st) n) then
        INR (MK_state_d (st_names st)
              (CONS (u, LParam (dest_some (table_get (st_names st) n))) (st_levels st))
              (st_exprs st) (st_decls st))
      else INL ErrParseError) /\
   (!st j er. applyLine (LRExpr j er) st = applyExprRec er j st) /\
   (!st dr. applyLine (LRDecl dr) st = applyDeclRec dr st)`;;

(* Monotonicity invariant Keeps across applyLine and parseLines *)
let KEEPS_DEF = new_definition
  `Keeps (st : state_d) (st' : state_d) <=>
     (!i n. table_get (st_names st) i = SOME n ==> table_get (st_names st') i = SOME n) /\
     (!j e. table_get (st_exprs st) j = SOME e ==> table_get (st_exprs st') j = SOME e) /\
     (!d. MEM d (st_decls st) ==> MEM d (st_decls st'))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] KEEPS_REFL\n%!";;
let KEEPS_REFL = prove
 (`!st. Keeps st st`,
  REWRITE_TAC[KEEPS_DEF]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] KEEPS_TRANS\n%!";;
let KEEPS_TRANS = prove
 (`!st1 st2 st3. Keeps st1 st2 /\ Keeps st2 st3 ==> Keeps st1 st3`,
  REWRITE_TAC[KEEPS_DEF] THEN MESON_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] APPLYEXPRREC_KEEPS\n%!";;
let APPLYEXPRREC_KEEPS = prove
 (`!er j st st'.
     applyExprRec er j st = INR st' ==> Keeps st st'`,
  MATCH_MP_TAC expr_rec_INDUCT THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[applyExprRec] THEN REPEAT GEN_TAC THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
  DISCH_THEN (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls; MEM_APPEND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TABLE_GET_INSERT_KEEP THEN ASM_REWRITE_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] APPLYDECLREC_KEEPS\n%!";;
let APPLYDECLREC_KEEPS = prove
 (`!dr st st'.
     applyDeclRec dr st = INR st' ==> Keeps st st'`,
  MATCH_MP_TAC decl_rec_INDUCT THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[applyDeclRec] THEN REPEAT GEN_TAC THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
  REWRITE_TAC[distinctness "sum"; injectivity "sum"] THEN
  DISCH_THEN (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls; MEM_APPEND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] APPLYLINE_KEEPS\n%!";;
let APPLYLINE_KEEPS = prove
 (`!lr st st'.
     applyLine lr st = INR st' ==> Keeps st st'`,
  MATCH_MP_TAC line_rec_INDUCT THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[applyLine] THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[KEEPS_REFL];
   REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[KEEPS_REFL];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls] THEN
   REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC TABLE_GET_INSERT_KEEP THEN ASM_REWRITE_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls] THEN
   REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC TABLE_GET_INSERT_KEEP THEN ASM_REWRITE_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls] THEN SIMP_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls] THEN SIMP_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls] THEN SIMP_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls] THEN SIMP_TAC[];
   MESON_TAC[APPLYEXPRREC_KEEPS];
   MESON_TAC[APPLYDECLREC_KEEPS]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] APPLYLINE_NAMEFALSE\n%!";;
let APPLYLINE_NAMEFALSE = prove
 (`!st st' i.
     table_get (st_names st) 0 = SOME NAnon /\
     applyLine (LRNameStr i 0 [70; 97; 108; 115; 101]) st = INR st'
     ==> table_get (st_names st') i = SOME falseName`,
  REPEAT GEN_TAC THEN REWRITE_TAC[applyLine] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
  STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[st_names; dest_some; GSYM falseName; TABLE_GET_INSERT_SAME]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] APPLYLINE_CONSTFALSE\n%!";;
let APPLYLINE_CONSTFALSE = prove
 (`!st st' j i.
     table_get (st_names st) i = SOME falseName /\
     applyLine (LRExpr j (ERConst i [])) st = INR st'
     ==> table_get (st_exprs st') j = SOME (EConst falseName [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[applyLine; applyExprRec; table_get_list; is_some] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
  STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[st_exprs; dest_some; TABLE_GET_INSERT_SAME]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] APPLYLINE_THMFALSE\n%!";;
let APPLYLINE_THMFALSE = prove
 (`!st st' k j v.
     table_get (st_exprs st) j = SOME (EConst falseName []) /\
     applyLine (LRDecl (DRThm k j v)) st = INR st'
     ==> ?n vl. MEM (DeclThm (MK_constant_val n [] (EConst falseName [])) vl) (st_decls st')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[applyLine; applyDeclRec] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
  STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[st_decls; dest_some; MEM_APPEND; MEM] THEN
  MESON_TAC[]);;

let parseLines = new_recursive_definition list_RECURSION
  `(!st. parseLines ([] : (num list) list) (st : state_d) : kernel_error + state_d = INR st) /\
   (!line rest st.
      parseLines (CONS line rest) st =
      sum_bind (scanLine line)
        (\lr. sum_bind (applyLine lr st) (parseLines rest)))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] PARSELINES_KEEPS\n%!";;
let PARSELINES_KEEPS = prove
 (`!lines st st'.
     parseLines lines st = INR st' ==> Keeps st st'`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[parseLines; injectivity "sum"] THEN
   DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[KEEPS_REFL];
   REPEAT GEN_TAC THEN REWRITE_TAC[parseLines] THEN
   SUM_CASES_TAC `scanLine h` THEN REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   SUM_CASES_TAC `applyLine a st` THEN REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   ASM_MESON_TAC[APPLYLINE_KEEPS; KEEPS_TRANS]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] PARSELINES_APPEND\n%!";;
let PARSELINES_APPEND = prove
 (`!ls1 ls2 st stFinal.
     parseLines (APPEND ls1 ls2) st = INR stFinal
     ==> ?stMid. parseLines ls1 st = INR stMid /\ parseLines ls2 stMid = INR stFinal`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; parseLines] THEN MESON_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; parseLines] THEN
   SUM_CASES_TAC `scanLine h` THEN REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   SUM_CASES_TAC `applyLine a st` THEN REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   ASM_MESON_TAC[]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] PARSELINES_CONS_STEP\n%!";;
let PARSELINES_CONS_STEP = prove
 (`!line rest st stFinal lr.
     scanLine line = INR lr /\
     parseLines (CONS line rest) st = INR stFinal
     ==> ?st'. applyLine lr st = INR st' /\ parseLines rest st' = INR stFinal`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[parseLines; sum_bind] THEN
  SUM_CASES_TAC `applyLine lr st` THEN REWRITE_TAC[sum_bind; distinctness "sum"] THEN
  MESON_TAC[]);;

(* Newline splitting over concatenated byte chunks *)
let concatBytes = new_recursive_definition list_RECURSION
  `(concatBytes ([] : (num list) list) = ([] : num list)) /\
   (!c rest. concatBytes (CONS c rest) = APPEND c (concatBytes rest))`;;

let splitLines_go = new_recursive_definition list_RECURSION
  `(!cur. splitLines_go ([] : num list) (cur : num list) = [cur]) /\
   (!b rest cur.
      splitLines_go (CONS b rest) cur =
      if b = 10 then CONS cur (splitLines_go rest [])
      else splitLines_go rest (APPEND cur [b]))`;;

let splitLines = new_definition
  `splitLines bs = splitLines_go bs []`;;

let noNewline = new_recursive_definition list_RECURSION
  `(noNewline ([] : num list) <=> T) /\
   (!b rest. noNewline (CONS b rest) <=> ~(b = 10) /\ noNewline rest)`;;

let allNoNewline = new_recursive_definition list_RECURSION
  `(allNoNewline ([] : (num list) list) <=> T) /\
   (!l rest. allNoNewline (CONS l rest) <=> noNewline l /\ allNoNewline rest)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SPLITLINES_GO_LINE\n%!";;
let SPLITLINES_GO_LINE = prove
 (`!l cur rest.
     noNewline l
     ==> splitLines_go (APPEND l (CONS 10 rest)) cur =
         CONS (APPEND cur l) (splitLines rest)`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[noNewline; APPEND; APPEND_NIL; splitLines_go; splitLines];
   REPEAT GEN_TAC THEN REWRITE_TAC[noNewline; APPEND; splitLines_go] THEN
   STRIP_TAC THEN ASM_SIMP_TAC[GSYM APPEND_ASSOC; APPEND]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SPLITLINES_LINE\n%!";;
let SPLITLINES_LINE = prove
 (`!l rest.
     noNewline l
     ==> splitLines (APPEND l (CONS 10 rest)) = CONS l (splitLines rest)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[splitLines] THEN
  MP_TAC (ISPECL [`l:num list`; `[]:num list`; `rest:num list`] SPLITLINES_GO_LINE) THEN
  ASM_REWRITE_TAC[APPEND; splitLines]);;

let joinLines = new_recursive_definition list_RECURSION
  `(!tail. joinLines ([] : (num list) list) (tail : num list) = tail) /\
   (!l rest tail.
      joinLines (CONS l rest) tail =
      APPEND l (CONS 10 (joinLines rest tail)))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] SPLITLINES_JOINLINES\n%!";;
let SPLITLINES_JOINLINES = prove
 (`!ls tail.
     allNoNewline ls
     ==> splitLines (joinLines ls tail) = APPEND ls (splitLines tail)`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[joinLines; APPEND];
   REPEAT GEN_TAC THEN REWRITE_TAC[allNoNewline; joinLines; APPEND] THEN
   STRIP_TAC THEN ASM_SIMP_TAC[SPLITLINES_LINE]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NONEWLINE_APPEND\n%!";;
let NONEWLINE_APPEND = prove
 (`!l1 l2. noNewline (APPEND l1 l2) <=> noNewline l1 /\ noNewline l2`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; noNewline; CONJ_ACI]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] ALLDIGITS_IMP_NONEWLINE\n%!";;
let ALLDIGITS_IMP_NONEWLINE = prove
 (`!ds. allDigits ds ==> noNewline ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[allDigits; noNewline] THEN
  ASM_SIMP_TAC[ISDIGIT_NE_10]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NONEWLINE_NATTOASCII\n%!";;
let NONEWLINE_NATTOASCII = prove
 (`!n. noNewline (natToAscii n)`,
  GEN_TAC THEN MATCH_MP_TAC ALLDIGITS_IMP_NONEWLINE THEN
  REWRITE_TAC[ALLDIGITS_NATTOASCII]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NONEWLINE_TEMPLATES\n%!";;
let NONEWLINE_TEMPLATES = prove
 (`(!i. noNewline (line_nameFalse i)) /\
   (!j i. noNewline (line_constFalse j i)) /\
   (!k nameId. noNewline (line_nameThm k nameId)) /\
   (!k j v. noNewline (line_thm k j v))`,
  REWRITE_TAC[line_nameFalse; line_constFalse; line_nameThm; line_thm;
              tpl_in; tpl_strFalse; tpl_strPre0; tpl_FalseClose; tpl_quoteClose;
              tpl_ie; tpl_constName; tpl_usNil; tpl_thmAll; tpl_lpsName;
              tpl_type; tpl_value; tpl_close;
              NONEWLINE_APPEND; NONEWLINE_NATTOASCII; noNewline; ARITH_EQ]);;

let parseChunks = new_definition
  `parseChunks (chunks : (num list) list) : kernel_error + (kdeclaration list) =
     sum_bind (parseLines (splitLines (concatBytes chunks)) StateD_init)
       (\st. INR (st_decls st))`;;

let preparePrelude = new_definition
  `preparePrelude (prelude : kdeclaration list) (ds : kdeclaration list) :
     kernel_error + (kdeclaration list) =
     INR (APPEND prelude ds)`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] MEM_PREPAREPRELUDE\n%!";;
let MEM_PREPAREPRELUDE = prove
 (`!prelude ds out d.
     preparePrelude prelude ds = INR out /\ (MEM d prelude \/ MEM d ds)
     ==> MEM d out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[preparePrelude; injectivity "sum"] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) MP_TAC) THEN
  REWRITE_TAC[MEM_APPEND]);;

let jsonWithTheoremFalse = new_definition
  `jsonWithTheoremFalse (chunks : (num list) list) <=>
     ?before between1 between2 between3 after i j k v nameId.
       allNoNewline before /\
       allNoNewline between1 /\
       allNoNewline between2 /\
       allNoNewline between3 /\
       concatBytes chunks =
         joinLines before
           (APPEND (line_nameFalse i)
             (CONS 10
               (joinLines between1
                 (APPEND (line_constFalse j i)
                   (CONS 10
                     (joinLines between2
                       (APPEND (line_nameThm k nameId)
                         (CONS 10
                           (joinLines between3
                             (APPEND (line_thm k j v)
                               (CONS 10 after)))))))))))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] PARSELINES_TEMPLATE\n%!";;
let PARSELINES_TEMPLATE = prove
 (`!before between1 between2 between3 after i j k v nameId st stFinal.
     table_get (st_names st) 0 = SOME NAnon /\
     parseLines
       (APPEND before
         (CONS (line_nameFalse i)
           (APPEND between1
             (CONS (line_constFalse j i)
               (APPEND between2
                 (CONS (line_nameThm k nameId)
                   (APPEND between3
                     (CONS (line_thm k j v) after))))))))
       st = INR stFinal
     ==> ?n vl. MEM (DeclThm (MK_constant_val n [] (EConst falseName [])) vl)
                  (st_decls stFinal)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN (MP_TAC o MATCH_MP PARSELINES_APPEND) THEN
  DISCH_THEN (X_CHOOSE_THEN `st1:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC (ISPECL [`line_nameFalse i`;
                  `APPEND between1 (CONS (line_constFalse j i) (APPEND between2 (CONS (line_nameThm k nameId) (APPEND between3 (CONS (line_thm k j v) after)))))`;
                  `st1:state_d`; `stFinal:state_d`; `LRNameStr i 0 [70; 97; 108; 115; 101]`]
            PARSELINES_CONS_STEP) THEN
  REWRITE_TAC[SCANLINE_NAMEFALSE] THEN
  DISCH_THEN (fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `st2:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN (MP_TAC o MATCH_MP PARSELINES_APPEND) THEN
  DISCH_THEN (X_CHOOSE_THEN `st3:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC (ISPECL [`line_constFalse j i`;
                  `APPEND between2 (CONS (line_nameThm k nameId) (APPEND between3 (CONS (line_thm k j v) after)))`;
                  `st3:state_d`; `stFinal:state_d`; `LRExpr j (ERConst i [])`]
            PARSELINES_CONS_STEP) THEN
  REWRITE_TAC[SCANLINE_CONSTFALSE] THEN
  DISCH_THEN (fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `st4:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN (MP_TAC o MATCH_MP PARSELINES_APPEND) THEN
  DISCH_THEN (X_CHOOSE_THEN `st5:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC (ISPECL [`line_nameThm k nameId`;
                  `APPEND between3 (CONS (line_thm k j v) after)`;
                  `st5:state_d`; `stFinal:state_d`; `LRNameStr k 0 (natToAscii nameId)`]
            PARSELINES_CONS_STEP) THEN
  REWRITE_TAC[SCANLINE_NAMETHM] THEN
  DISCH_THEN (fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `st6:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN (MP_TAC o MATCH_MP PARSELINES_APPEND) THEN
  DISCH_THEN (X_CHOOSE_THEN `st7:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC (ISPECL [`line_thm k j v`; `after:(num list) list`;
                  `st7:state_d`; `stFinal:state_d`; `LRDecl (DRThm k j v)`]
            PARSELINES_CONS_STEP) THEN
  REWRITE_TAC[SCANLINE_THM] THEN
  DISCH_THEN (fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `st8:state_d` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `table_get (st_names st1) 0 = SOME NAnon` ASSUME_TAC THENL
  [ASM_MESON_TAC[PARSELINES_KEEPS; KEEPS_DEF];
   SUBGOAL_THEN `table_get (st_names st2) i = SOME falseName` ASSUME_TAC THENL
   [ASM_MESON_TAC[APPLYLINE_NAMEFALSE];
    SUBGOAL_THEN `table_get (st_names st3) i = SOME falseName` ASSUME_TAC THENL
    [ASM_MESON_TAC[PARSELINES_KEEPS; KEEPS_DEF];
     SUBGOAL_THEN `table_get (st_exprs st4) j = SOME (EConst falseName [])` ASSUME_TAC THENL
     [ASM_MESON_TAC[APPLYLINE_CONSTFALSE];
      SUBGOAL_THEN `table_get (st_exprs st5) j = SOME (EConst falseName [])` ASSUME_TAC THENL
      [ASM_MESON_TAC[PARSELINES_KEEPS; KEEPS_DEF];
       SUBGOAL_THEN `table_get (st_exprs st6) j = SOME (EConst falseName [])` ASSUME_TAC THENL
       [ASM_MESON_TAC[APPLYLINE_KEEPS; KEEPS_DEF];
        SUBGOAL_THEN `table_get (st_exprs st7) j = SOME (EConst falseName [])` ASSUME_TAC THENL
        [ASM_MESON_TAC[PARSELINES_KEEPS; KEEPS_DEF];
         MP_TAC (ISPECL [`st7:state_d`; `st8:state_d`; `k:num`; `j:num`; `v:num`]
                   APPLYLINE_THMFALSE) THEN
         ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
         MAP_EVERY EXISTS_TAC [`n:kname`; `vl:kexpr`] THEN
         ASM_MESON_TAC[PARSELINES_KEEPS; KEEPS_DEF]]]]]]]]);;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] PARSECHUNKS_JSONWITHTHEOREMFALSE\n%!";;
let PARSECHUNKS_JSONWITHTHEOREMFALSE = prove
 (`!chunks ds.
     jsonWithTheoremFalse chunks /\ parseChunks chunks = INR ds
     ==> ?n v. MEM (DeclThm (MK_constant_val n [] (EConst falseName [])) v) ds`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jsonWithTheoremFalse; parseChunks] THEN
  DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[SPLITLINES_JOINLINES; SPLITLINES_LINE; NONEWLINE_TEMPLATES] THEN
  SUM_CASES_TAC
    `parseLines
       (APPEND before
         (CONS (line_nameFalse i)
           (APPEND between1
             (CONS (line_constFalse j i)
               (APPEND between2
                 (CONS (line_nameThm k nameId)
                   (APPEND between3
                     (CONS (line_thm k j v) (splitLines after)))))))))
       StateD_init` THEN
  REWRITE_TAC[sum_bind; distinctness "sum"; injectivity "sum"] THEN
  DISCH_THEN (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC PARSELINES_TEMPLATE THEN
  MAP_EVERY EXISTS_TAC
    [`before:(num list) list`; `between1:(num list) list`;
     `between2:(num list) list`; `between3:(num list) list`;
     `splitLines after`; `i:num`; `j:num`; `k:num`; `v:num`; `nameId:num`;
     `StateD_init`] THEN
  ASM_REWRITE_TAC[STATED_INIT; st_names; table_get; FST; SND]);;

let runPipeline = new_definition
  `runPipeline (chunks : (num list) list) =
     sum_bind builtinPreludeE
       (\pp. sum_bind (parseChunks chunks)
               (\ds. sum_bind (preparePrelude (FST pp) ds)
                       (\all. checkDecls ModeVerified (SND pp) all)))`;;

let () = if Sys.getenv_opt "CONLECHE_TRACE" = Some "1" then Printf.printf "[CHECKER] NO_FALSE_DECLARATION\n%!";;
let NO_FALSE_DECLARATION = prove
 (`!S chunks.
     SetTheory S /\ jsonWithTheoremFalse chunks
     ==> ?e. runPipeline chunks = INL e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[runPipeline; builtinPreludeE; sum_bind; FST; SND] THEN
  SUM_CASES_TAC `parseChunks chunks` THEN
  REWRITE_TAC[sum_bind; preparePrelude; FST; SND; injectivity "sum"] THENL
  [MESON_TAC[];
   SUM_CASES_TAC
     `checkDecls ModeVerified (MK_pin_set 0 (ESort LZero) (ESort LZero))
        (APPEND builtinPreludeDecls a)` THEN
   REWRITE_TAC[injectivity "sum"; distinctness "sum"] THENL
   [MESON_TAC[];
    MP_TAC (ISPECL [`chunks:(num list) list`; `a:kdeclaration list`]
              PARSECHUNKS_JSONWITHTHEOREMFALSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `n:kname` (X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)) THEN
    MP_TAC (ISPECL [`S:st_ops`;
                    `MK_pin_set 0 (ESort LZero) (ESort LZero)`;
                    `APPEND builtinPreludeDecls a`;
                    `a':kenv`; `n:kname`; `[]:kname list`; `v:kexpr`]
              NO_FALSE_THEOREM_ACCEPTED) THEN
    ASM_REWRITE_TAC[MEM_APPEND]]]);;

(* ------------------------------------------------------------------------- *)
(* 11. Capstones under the primitive upstream foundation                    *)
(* ------------------------------------------------------------------------- *)

let MODEL_EXISTS_FROM_CORE = prove
 (`!C pins ds env. SetTheoryCore (C:V set_core) /\
     checkDecls ModeVerified pins ds = INR env ==> Model (ST_ops C) env`,
  MESON_TAC[ST_FROM_CORE; MODEL_EXISTS]);;

let NO_PROOF_OF_FALSE_FROM_CORE = prove
 (`!C pins ds env c. SetTheoryCore (C:V set_core) /\
     checkDecls ModeVerified pins ds = INR env /\ MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst falseName [] ==> F`,
  MESON_TAC[ST_FROM_CORE; NO_PROOF_OF_FALSE_CACHED]);;

let NO_FALSE_DECLARATION_FROM_CORE = prove
 (`!C chunks. SetTheoryCore (C:V set_core) /\ jsonWithTheoremFalse chunks
     ==> ?e. runPipeline chunks = INL e`,
  MESON_TAC[ST_FROM_CORE; NO_FALSE_DECLARATION]);;

(* These remain statements about this repository's current reduced checker
   and parser. Connecting the core does not assert upstream completeness. *)

let () =
  let ax = axioms () in
  Printf.printf "\n==================================================================\n";
  Printf.printf "Current ConLeche HOL checker proofs replayed from the primitive core\n";
  Printf.printf "Active HOL Light Axioms: %d (expected 3: INFINITY_AX, SELECT_AX, ETA_AX)\n"
    (List.length ax);
  assert (List.length ax = 3);
  List.iter (fun (name, th) ->
    assert (hyp th = []);
    Printf.printf "\n[VERIFIED] %s:\n  %s\n" name (string_of_thm th))
    [("LFPFAMSET_EQ", LFPFAMSET_EQ);
     ("LFPFAMSET_INDUCTION", LFPFAMSET_INDUCTION);
     ("DENOTES_FUNCTIONAL", DENOTES_FUNCTIONAL);
     ("RED_SOUND", RED_SOUND);
     ("DEFEQ_SOUND", DEFEQ_SOUND);
     ("DEFEQIN_SOUND", DEFEQIN_SOUND);
     ("INFER_SOUND", INFER_SOUND);
     ("WHNF_SOUND", WHNF_SOUND);
     ("INFERTYPE_SOUND", INFERTYPE_SOUND);
     ("ISDEFEQ_SOUND", ISDEFEQ_SOUND);
     ("CHECKDECLSPURE_SOUND", CHECKDECLSPURE_SOUND);
     ("CHECKDECLS_SOUND", CHECKDECLS_SOUND);
     ("PARSECHUNKS_JSONWITHTHEOREMFALSE", PARSECHUNKS_JSONWITHTHEOREMFALSE);
     ("MODEL_EXISTS", MODEL_EXISTS);
     ("NO_PROOF_OF_FALSE_CACHED", NO_PROOF_OF_FALSE_CACHED);
     ("NO_PROOF_OF_EMPTY_CACHED", NO_PROOF_OF_EMPTY_CACHED);
     ("NO_FALSE_THEOREM_ACCEPTED", NO_FALSE_THEOREM_ACCEPTED);
     ("NO_FALSE_DECLARATION", NO_FALSE_DECLARATION);
     ("MODEL_EXISTS_FROM_CORE", MODEL_EXISTS_FROM_CORE);
     ("NO_PROOF_OF_FALSE_FROM_CORE", NO_PROOF_OF_FALSE_FROM_CORE);
     ("NO_FALSE_DECLARATION_FROM_CORE", NO_FALSE_DECLARATION_FROM_CORE)];
  Printf.printf "==================================================================\n%!";;
