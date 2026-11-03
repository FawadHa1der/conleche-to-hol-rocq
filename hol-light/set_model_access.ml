(* Bounded accessibility, SetModel/Access.lean.
   HOL's datatype package only handles finitary constructor arities. We encode
   Brouwer trees as predicates on finite paths, restrict to the inductively
   generated trees, and derive their polymorphic recursor. No axioms or
   additional set-theory premise are introduced. *)
let c_bLeaf = new_definition `c_bLeaf (p:A list) <=> F`;;
let c_bNode = new_recursive_definition list_RECURSION
 `(c_bNode (f:A->A list->bool) [] <=> T) /\
  (!a p. c_bNode f (CONS a p) <=> f a p)`;;
let C_BT_RULES,C_BT_INDUCT,C_BT_CASES = new_inductive_definition
 `c_bTree (c_bLeaf:A list->bool) /\
  (!f:A->A list->bool. (!a. c_bTree (f a)) ==> c_bTree (c_bNode f))`;;
let C_BT_STRONG_INDUCT = prove
 (`!p:(A list->bool)->bool. p c_bLeaf /\
    (!f:A->A list->bool. (!j. c_bTree (f j) /\ p (f j)) ==> p (c_bNode f))
    ==> !t. c_bTree t ==> p t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t:A list->bool. c_bTree t ==> c_bTree t /\ p t` ASSUME_TAC THENL
  [MATCH_MP_TAC C_BT_INDUCT THEN ASM_MESON_TAC[C_BT_RULES]; ASM_MESON_TAC[]]);;
let () = Printf.printf "[ACCESS CHECK] C_BLEAF_NE_NODE\n%!";;
let C_BLEAF_NE_NODE = prove
 (`!f:A->A list->bool. ~(c_bLeaf = c_bNode f)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th -> MP_TAC (AP_THM th `[]:A list`)) THEN REWRITE_TAC[c_bLeaf; c_bNode]);;
let () = Printf.printf "[ACCESS CHECK] C_BNODE_INJ\n%!";;
let C_BNODE_INJ = prove
 (`!f g:A->A list->bool. c_bNode f = c_bNode g <=> f = g`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
  [DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
   FIRST_X_ASSUM (fun th -> MP_TAC (AP_THM th `CONS (x:A) (x':A list)`)) THEN REWRITE_TAC[c_bNode];
   SIMP_TAC[]]);;
let C_BFOLD_RULES,C_BFOLD_INDUCT,C_BFOLD_CASES = new_inductive_definition
 `(!z:B h:(A->B)->B. c_bFold z h (c_bLeaf:A list->bool) z) /\
  (!z:B h:(A->B)->B f:A->A list->bool s:A->B.
    (!a. c_bFold z h (f a) (s a)) ==> c_bFold z h (c_bNode f) (h s))`;;
let () = Printf.printf "[ACCESS CHECK] C_BFOLD_TREE\n%!";;
let C_BFOLD_TREE = prove
 (`!z:B h:(A->B)->B t v. c_bFold z h t v ==> c_bTree t`,
  MATCH_MP_TAC C_BFOLD_INDUCT THEN MESON_TAC[C_BT_RULES]);;
let () = Printf.printf "[ACCESS CHECK] C_BFOLD_EXISTS\n%!";;
let C_BFOLD_EXISTS = prove
 (`!t:A list->bool. c_bTree t ==> !z:B h:(A->B)->B. ?v. c_bFold z h t v`,
  MATCH_MP_TAC C_BT_INDUCT THEN CONJ_TAC THENL
  [MESON_TAC[C_BFOLD_RULES];
   REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
   SUBGOAL_THEN `?s:A->B. !a. c_bFold z h ((f:A->A list->bool) a) (s a)`
    (X_CHOOSE_THEN `s:A->B` ASSUME_TAC) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_MESON_TAC[];
    EXISTS_TAC `(h:(A->B)->B) s` THEN ASM_MESON_TAC[C_BFOLD_RULES]]]);;
let () = Printf.printf "[ACCESS CHECK] C_BFOLD_UNIQUE\n%!";;
let C_BFOLD_UNIQUE = prove
 (`!z:B h:(A->B)->B t v. c_bFold z h t v ==> !v'. c_bFold z h t v' ==> v = v'`,
  MATCH_MP_TAC C_BFOLD_INDUCT THEN CONJ_TAC THENL
  [REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[C_BFOLD_CASES] THEN
   MESON_TAC[C_BLEAF_NE_NODE];
   REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `v':B` THEN
   ONCE_REWRITE_TAC[C_BFOLD_CASES] THEN
   DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `g:A->A list->bool` (X_CHOOSE_THEN `s':A->B` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[C_BLEAF_NE_NODE];
    SUBGOAL_THEN `(f:A->A list->bool) = g` SUBST_ALL_TAC THENL
    [ASM_MESON_TAC[C_BNODE_INJ]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->B) = s'` ASSUME_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]]]);;
let c_bRec = new_definition
 `c_bRec (z:B) (h:(A->B)->B) t = @v. c_bFold z h t v`;;
let () = Printf.printf "[ACCESS CHECK] C_BREC_SPEC\n%!";;
let C_BREC_SPEC = prove
 (`!z:B h:(A->B)->B t. c_bTree t ==> c_bFold z h t (c_bRec z h t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_bRec] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[C_BFOLD_EXISTS]);;
let () = Printf.printf "[ACCESS CHECK] C_BREC_LEAF\n%!";;
let C_BREC_LEAF = prove
 (`!z:B h:(A->B)->B. c_bRec z h c_bLeaf = z`,
  MESON_TAC[C_BREC_SPEC; C_BT_RULES; C_BFOLD_RULES; C_BFOLD_UNIQUE]);;
let () = Printf.printf "[ACCESS CHECK] C_BREC_NODE\n%!";;
let C_BREC_NODE = prove
 (`!z:B h:(A->B)->B f:A->A list->bool. (!a. c_bTree (f a)) ==>
   c_bRec z h (c_bNode f) = h (\a. c_bRec z h (f a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_bFold (z:B) (h:(A->B)->B) (c_bNode f) (h (\a. c_bRec z h (f a)))` ASSUME_TAC THENL
  [MATCH_MP_TAC (CONJUNCT2 C_BFOLD_RULES) THEN ASM_SIMP_TAC[C_BREC_SPEC];
   ASM_MESON_TAC[C_BREC_SPEC; C_BT_RULES; C_BFOLD_UNIQUE]]);;
let c_inTup = new_definition
 `c_inTup (C:A set_core) k is x (t:num#A#A) <=> FST t < k /\
   c_mem C (FST (SND t)) (is (FST t)) /\ c_mem C (SND (SND t)) (c_app C (x (FST t)) (FST (SND t)))`;;
let c_accTuple = new_definition
 `c_accTuple (C:A set_core) w ki isi ko iso phi a <=>
   !x. c_inTupleSpace C w ki isi x ==> !m i y. m < ko /\ c_mem C i (iso m) /\ c_mem C y (c_app C (phi x m) i) ==>
    ?b g:A->num#A#A. c_subset C b a /\ (!j. c_mem C j b ==> c_inTup C ki isi x (g j)) /\
      !x'. c_inTupleSpace C w ki isi x' /\ (!j. c_mem C j b ==> c_inTup C ki isi x' (g j)) ==> c_mem C y (c_app C (phi x' m) i)`;;
let c_accPathsN = new_recursive_definition num_RECURSION
 `(c_accPathsN (C:A set_core) a 0 = c_unit C) /\
  (!n. c_accPathsN C a (SUC n) = c_sigmaPairs C a (\j. c_accPathsN C a n))`;;
let c_accPaths = new_definition
 `c_accPaths (C:A set_core) a = c_natUnion C (c_accPathsN C a)`;;
let () = Printf.printf "[ACCESS CHECK] C_PT_MEM_ACCPATHS\n%!";;
let C_PT_MEM_ACCPATHS = prove
 (`!C a. SetTheoryCore (C:A set_core) ==> c_mem C (c_pt C) (c_accPaths C a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[c_accPaths; C_MEM_NATUNION] THEN
  EXISTS_TAC `0` THEN ASM_SIMP_TAC[c_accPathsN; c_unit; C_MEM_SING]);;
let () = Printf.printf "[ACCESS CHECK] C_KPAIR_MEM_ACCPATHS\n%!";;
let C_KPAIR_MEM_ACCPATHS = prove
 (`!C a x p. SetTheoryCore (C:A set_core) /\ c_mem C x a /\ c_mem C p (c_accPaths C a)
    ==> c_mem C (c_kpair C x p) (c_accPaths C a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `c_mem (C:A set_core) p (c_accPaths C a)` THEN
  ASM_SIMP_TAC[c_accPaths; C_MEM_NATUNION] THEN DISCH_THEN (X_CHOOSE_THEN `n:num` ASSUME_TAC) THEN
  EXISTS_TAC `SUC n` THEN ASM_SIMP_TAC[c_accPathsN; C_MEM_SIGMA_PAIRS] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[ACCESS CHECK] C_ACCPATHS_MEM\n%!";;
let C_ACCPATHS_MEM = prove
 (`!C w a. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C a (c_tg C w) ==> c_mem C (c_accPaths C a) (c_tg C w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_accPaths] THEN MATCH_MP_TAC C_NATUNION_MEM_TG_POS THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THENL
  [ASM_SIMP_TAC[c_accPathsN; C_UNIT_MEM_TG];
   REWRITE_TAC[c_accPathsN] THEN MATCH_MP_TAC C_TG_SIGMA_PAIRS_MEM THEN ASM_SIMP_TAC[C_TG_POS]]);;
let c_binUnion = new_definition `c_binUnion (C:A set_core) a b = c_union C (c_pair C a b)`;;
let () = Printf.printf "[ACCESS CHECK] C_MEM_BINUNION\n%!";;
let C_MEM_BINUNION = prove
 (`!C a b z. SetTheoryCore (C:A set_core) ==> (c_mem C z (c_binUnion C a b) <=> c_mem C z a \/ c_mem C z b)`,
  SIMP_TAC[c_binUnion; C_MEM_UNION; C_MEM_PAIR] THEN MESON_TAC[]);;
let c_emptyTup = new_definition
 `c_emptyTup (C:A set_core) (is:num->A) m = c_famOf C (\i. c_empty C) (is m)`;;
let c_unionTup = new_definition
 `c_unionTup (C:A set_core) (is:num->A) a g m = c_famOf C (\i. c_union C (c_image C (\j. c_app C (g j m) i) a)) (is m)`;;
let c_stage = new_definition
 `c_stage (C:A set_core) is phi a t = c_bRec (c_emptyTup C is) (\g:A->num->A. phi (c_unionTup C is a g)) t`;;
let c_code = new_definition
 `c_code (C:A set_core) a t = c_bRec (c_empty C)
    (\f:A->A. c_binUnion C (c_unit C) (c_union C (c_image C (\j. c_image C (c_kpair C j) (f j)) a))) t`;;
let () = Printf.printf "[ACCESS CHECK] C_STAGE_LEAF\n%!";;
let C_STAGE_LEAF = prove
 (`!C is phi a. c_stage (C:A set_core) is phi a c_bLeaf = c_emptyTup C is`, REWRITE_TAC[c_stage; C_BREC_LEAF]);;
let () = Printf.printf "[ACCESS CHECK] C_STAGE_NODE\n%!";;
let C_STAGE_NODE = prove
 (`!C is phi a f:A->A list->bool. (!j. c_bTree (f j)) ==>
    c_stage C is phi a (c_bNode f) = phi (c_unionTup C is a (\j. c_stage C is phi a (f j)))`,
  SIMP_TAC[c_stage; C_BREC_NODE]);;
let () = Printf.printf "[ACCESS CHECK] C_CODE_LEAF\n%!";;
let C_CODE_LEAF = prove
 (`!C a. c_code (C:A set_core) a c_bLeaf = c_empty C`, REWRITE_TAC[c_code; C_BREC_LEAF]);;
let () = Printf.printf "[ACCESS CHECK] C_CODE_NODE\n%!";;
let C_CODE_NODE = prove
 (`!C a f:A->A list->bool. (!j. c_bTree (f j)) ==>
    c_code C a (c_bNode f) = c_binUnion C (c_unit C)
      (c_union C (c_image C (\j. c_image C (c_kpair C j) (c_code C a (f j))) a))`,
  SIMP_TAC[c_code; C_BREC_NODE]);;
let () = Printf.printf "[ACCESS CHECK] C_MEM_CODE_NODE\n%!";;
let C_MEM_CODE_NODE = prove
 (`!C a f p. SetTheoryCore (C:A set_core) /\ (!j. c_bTree (f j)) ==>
    (c_mem C p (c_code C a (c_bNode f)) <=> p = c_pt C \/ ?j q. c_mem C j a /\ c_mem C q (c_code C a (f j)) /\ p = c_kpair C j q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[C_CODE_NODE; C_MEM_BINUNION; c_unit; C_MEM_SING; C_MEM_FAMUNION; C_MEM_IMAGE] THEN MESON_TAC[]);;
let () = Printf.printf "[ACCESS CHECK] C_CODE_SUB\n%!";;
let C_CODE_SUB = prove
 (`!t:A list->bool. c_bTree t ==> !C a. SetTheoryCore (C:A set_core) ==> c_subset C (c_code C a t) (c_accPaths C a)`,
  MATCH_MP_TAC C_BT_STRONG_INDUCT THEN CONJ_TAC THENL
  [SIMP_TAC[C_CODE_LEAF; C_EMPTY_SUBSET];
   REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   SUBGOAL_THEN `!j:A. c_bTree ((f:A->A list->bool) j)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
   REWRITE_TAC[c_subset] THEN X_GEN_TAC `p:A` THEN ASM_SIMP_TAC[C_MEM_CODE_NODE] THEN
   DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC))) THENL
   [ASM_SIMP_TAC[C_PT_MEM_ACCPATHS];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC C_KPAIR_MEM_ACCPATHS THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[c_subset]]]);;
let () = Printf.printf "[ACCESS CHECK] C_CODE_CHILDREN\n%!";;
let C_CODE_CHILDREN = prove
 (`!C a f g. SetTheoryCore (C:A set_core) /\ (!j. c_bTree (f j)) /\ (!j. c_bTree (g j)) /\
    c_code C a (c_bNode f) = c_code C a (c_bNode g) ==> !j. c_mem C j a ==> c_code C a (f j) = c_code C a (g j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `C:A set_core` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A` THEN
  SUBGOAL_THEN `(c_mem (C:A set_core) (c_kpair C j q) (c_code C a (c_bNode f)) <=> c_mem C q (c_code C a (f j))) /\
    (c_mem C (c_kpair C j q) (c_code C a (c_bNode g)) <=> c_mem C q (c_code C a (g j)))` MP_TAC THENL
  [ASM_SIMP_TAC[C_MEM_CODE_NODE] THEN ASM_MESON_TAC[C_PT_NE_KPAIR; C_KPAIR_INJ]; ASM_MESON_TAC[]]);;
let () = Printf.printf "[ACCESS CHECK] C_CODE_NODE_NE_EMPTY\n%!";;
let C_CODE_NODE_NE_EMPTY = prove
 (`!C a f. SetTheoryCore (C:A set_core) /\ (!j. c_bTree (f j)) ==> ~(c_code C a (c_bNode f) = c_empty C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_pt C) (c_code C a (c_bNode f))` MP_TAC THENL
  [ASM_SIMP_TAC[C_MEM_CODE_NODE]; ASM_SIMP_TAC[C_NOT_MEM_EMPTY]]);;
let () = Printf.printf "[ACCESS CHECK] C_STAGE_EQ_OF_CODE\n%!";;
let C_STAGE_EQ_OF_CODE = prove
 (`!t:A list->bool. c_bTree t ==> !C is phi a t'. SetTheoryCore (C:A set_core) /\ c_bTree t' /\ c_code C a t = c_code C a t'
    ==> c_stage C is phi a t = c_stage C is phi a t'`,
  MATCH_MP_TAC C_BT_STRONG_INDUCT THEN CONJ_TAC THENL
  [REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC (SPEC `t':A list->bool` C_BT_CASES) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `g:A->A list->bool` STRIP_ASSUME_TAC)) THENL
   [REFL_TAC; ASM_MESON_TAC[C_CODE_LEAF; C_CODE_NODE_NE_EMPTY]];
   X_GEN_TAC `f:A->A list->bool` THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC (SPEC `t':A list->bool` C_BT_CASES) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `g:A->A list->bool` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[C_CODE_LEAF; C_CODE_NODE_NE_EMPTY]; ALL_TAC] THEN
   SUBGOAL_THEN `!j:A. c_bTree ((f:A->A list->bool) j)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[C_STAGE_NODE] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
   REWRITE_TAC[c_unionTup] THEN MATCH_MP_TAC C_FAMOF_CONGR THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
   AP_TERM_TAC THEN MATCH_MP_TAC C_IMAGE_CONGR THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
   SUBGOAL_THEN `c_stage (C:A set_core) is phi a ((f:A->A list->bool) j) = c_stage C is phi a ((g:A->A list->bool) j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[C_CODE_CHILDREN]; ASM_REWRITE_TAC[]]]);;
let () = Printf.printf "[ACCESS CHECK] C_EMPTYTUP_MEM\n%!";;
let C_EMPTYTUP_MEM = prove
 (`!C w k is. SetTheoryCore (C:A set_core) ==> c_inTupleSpace C w k is (c_emptyTup C is)`,
  SIMP_TAC[c_inTupleSpace; c_emptyTup; C_FAMOF_MEM_FAMSPACE; C_EMPTY_MEM_STRICTU]);;
let () = Printf.printf "[ACCESS CHECK] C_UNIONTUP_MEM\n%!";;
let C_UNIONTUP_MEM = prove
 (`!C w k is a g. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C a (c_tg C w) /\
    (!j. c_mem C j a ==> c_inTupleSpace C w k is (g j)) ==> c_inTupleSpace C w k is (c_unionTup C is a g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_inTupleSpace; c_unionTup] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_FAMOF_MEM_FAMSPACE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_STRICTU_FAMUNION_MEM THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[c_inTupleSpace; C_FAMSPACE_APP]);;
let () = Printf.printf "[ACCESS CHECK] C_STAGE_MEM\n%!";;
let C_STAGE_MEM = prove
 (`!t:A list->bool. c_bTree t ==> !C w k is phi a. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C a (c_tg C w) /\
    c_mapsTuple C w k is phi ==> c_inTupleSpace C w k is (c_stage C is phi a t)`,
  MATCH_MP_TAC C_BT_STRONG_INDUCT THEN CONJ_TAC THENL
  [SIMP_TAC[C_STAGE_LEAF; C_EMPTYTUP_MEM];
   REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `!j:A. c_bTree ((f:A->A list->bool) j)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[C_STAGE_NODE] THEN ASM_MESON_TAC[c_mapsTuple; C_UNIONTUP_MEM]]);;
let c_pick = new_definition
 `c_pick (C:A set_core) a code = if (?t. c_bTree t /\ c_code C a t = code)
    then @t. c_bTree t /\ c_code C a t = code else c_bLeaf`;;
let () = Printf.printf "[ACCESS CHECK] C_PICK_TREE\n%!";;
let C_PICK_TREE = prove
 (`!C a code. c_bTree (c_pick (C:A set_core) a code)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_pick] THEN COND_CASES_TAC THENL
  [SUBGOAL_THEN `c_bTree (@t:A list->bool. c_bTree t /\ c_code (C:A set_core) a t = code) /\
     c_code C a (@t. c_bTree t /\ c_code C a t = code) = code` MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]; MESON_TAC[]]; SIMP_TAC[C_BT_RULES]]);;
let () = Printf.printf "[ACCESS CHECK] C_PICK_CODE\n%!";;
let C_PICK_CODE = prove
 (`!C a t. c_bTree t ==> c_code (C:A set_core) a (c_pick C a (c_code C a t)) = c_code C a t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `?t'. c_bTree t' /\ c_code (C:A set_core) a t' = c_code C a t` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[c_pick] THEN
  SUBGOAL_THEN `c_bTree (@t'. c_bTree t' /\ c_code (C:A set_core) a t' = c_code C a t) /\
    c_code C a (@t'. c_bTree t' /\ c_code C a t' = c_code C a t) = c_code C a t` MP_TAC THENL
  [CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]; MESON_TAC[]]);;
let c_limTup = new_definition
 `c_limTup (C:A set_core) is phi a m = c_famOf C (\i. c_union C (c_image C
   (\code. c_app C (c_stage C is phi a (c_pick C a code) m) i) (c_power C (c_accPaths C a)))) (is m)`;;
let () = Printf.printf "[ACCESS CHECK] C_MEM_LIMTUP\n%!";;
let C_MEM_LIMTUP = prove
 (`!C is phi a m i y. SetTheoryCore (C:A set_core) /\ c_mem C i (is m) ==>
   (c_mem C y (c_app C (c_limTup C is phi a m) i) <=> ?t. c_bTree t /\ c_mem C y (c_app C (c_stage C is phi a t m) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[c_limTup; C_APP_FAMOF; C_MEM_FAMUNION] THEN EQ_TAC THENL
  [DISCH_THEN (X_CHOOSE_THEN `code:A` STRIP_ASSUME_TAC) THEN EXISTS_TAC `c_pick (C:A set_core) a code` THEN ASM_SIMP_TAC[C_PICK_TREE];
   DISCH_THEN (X_CHOOSE_THEN `t:A list->bool` STRIP_ASSUME_TAC) THEN EXISTS_TAC `c_code (C:A set_core) a t` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[C_MEM_POWER] THEN ASM_MESON_TAC[C_CODE_SUB; c_subset];
    SUBGOAL_THEN `c_stage (C:A set_core) is phi a (c_pick C a (c_code C a t)) = c_stage C is phi a t` ASSUME_TAC THENL
    [MP_TAC (SPEC `c_pick (C:A set_core) a (c_code C a t)` C_STAGE_EQ_OF_CODE) THEN
     REWRITE_TAC[C_PICK_TREE] THEN DISCH_THEN (MP_TAC o SPECL [`C:A set_core`; `is:num->A`; `phi:(num->A)->num->A`; `a:A`; `t:A list->bool`]) THEN
     ASM_SIMP_TAC[C_PICK_CODE]; ASM_REWRITE_TAC[]]]]);;
let () = Printf.printf "[ACCESS CHECK] C_LIMTUP_MEM\n%!";;
let C_LIMTUP_MEM = prove
 (`!C w k is phi a. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C a (c_tg C w) /\ c_mapsTuple C w k is phi
    ==> c_inTupleSpace C w k is (c_limTup C is phi a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_inTupleSpace; c_limTup] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_FAMOF_MEM_FAMSPACE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_STRICTU_FAMUNION_MEM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [ASM_MESON_TAC[C_TG_POWER_MEM; C_TG_POS; C_ACCPATHS_MEM];
   ASM_MESON_TAC[C_FAMSPACE_APP; c_inTupleSpace; C_STAGE_MEM; C_PICK_TREE]]);;
let () = Printf.printf "[ACCESS CHECK] C_MEM_UNIONTUP\n%!";;
let C_MEM_UNIONTUP = prove
 (`!C is a g m i y. SetTheoryCore (C:A set_core) /\ c_mem C i (is m) ==>
   (c_mem C y (c_app C (c_unionTup C is a g m) i) <=> ?j. c_mem C j a /\ c_mem C y (c_app C (g j m) i))`,
  SIMP_TAC[c_unionTup; C_APP_FAMOF; C_MEM_FAMUNION]);;
let () = Printf.printf "[ACCESS CHECK] C_CLOSED_OF_ACC\n%!";;
let C_CLOSED_OF_ACC = prove
 (`!C w k is phi a. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C a (c_tg C w) /\
    c_mapsTuple C w k is phi /\ c_accTuple C w k is k is phi a ==> ?l. c_isClosedTuple C w k is phi l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `c_limTup (C:A set_core) is phi a` THEN
  ASM_SIMP_TAC[c_isClosedTuple; C_LIMTUP_MEM] THEN REWRITE_TAC[c_tupleLe; c_famLe; c_subset] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC (REWRITE_RULE[c_accTuple] (ASSUME `c_accTuple (C:A set_core) w k is k is phi a`)) THEN
  DISCH_THEN (MP_TAC o SPEC `c_limTup (C:A set_core) is phi a`) THEN ASM_SIMP_TAC[C_LIMTUP_MEM] THEN
  DISCH_THEN (MP_TAC o SPECL [`m:num`; `i:A`; `x:A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `g:A->num#A#A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?f:A->A list->bool. !j. c_bTree (f j) /\
    (c_mem (C:A set_core) j b ==> c_mem C (SND (SND (g j)))
      (c_app C (c_stage C is phi a (f j) (FST (g j))) (FST (SND (g j)))))`
    (X_CHOOSE_THEN `f:A->A list->bool` ASSUME_TAC) THENL
  [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:A` THEN ASM_CASES_TAC `c_mem (C:A set_core) j b` THENL
   [SUBGOAL_THEN `c_inTup (C:A set_core) k is (c_limTup C is phi a) ((g:A->num#A#A) j)` MP_TAC THENL
    [ASM_MESON_TAC[]; REWRITE_TAC[c_inTup] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[C_MEM_LIMTUP]];
    EXISTS_TAC `c_bLeaf:A list->bool` THEN ASM_SIMP_TAC[C_BT_RULES]]; ALL_TAC] THEN
  SUBGOAL_THEN `!j:A. c_bTree ((f:A->A list->bool) j)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[C_MEM_LIMTUP] THEN EXISTS_TAC `c_bNode (f:A->A list->bool)` THEN
  ASM_SIMP_TAC[C_BT_RULES; C_STAGE_NODE] THEN
  SUBGOAL_THEN `c_inTupleSpace (C:A set_core) w k is (c_unionTup C is a (\j. c_stage C is phi a (f j)))` ASSUME_TAC THENL
  [MATCH_MP_TAC C_UNIONTUP_MEM THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[C_STAGE_MEM]; ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> if is_forall (concl th) &&
    type_of (fst (dest_forall (concl th))) = `:num->A` then MATCH_MP_TAC th else failwith "seek support transport") THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_inTup (C:A set_core) k is (c_limTup C is phi a) ((g:A->num#A#A) j)` MP_TAC THENL
  [ASM_MESON_TAC[]; REWRITE_TAC[c_inTup] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   ASM_SIMP_TAC[C_MEM_UNIONTUP] THEN EXISTS_TAC `j:A` THEN ASM_MESON_TAC[c_subset]]);;
let () = Printf.printf "[ACCESS CHECK] C_CLOSEDTUPLE_ZERO\n%!";;
let C_CLOSEDTUPLE_ZERO = prove
 (`!C k is phi. SetTheoryCore (C:A set_core) /\ c_mapsTuple C 0 k is phi ==> ?l. c_isClosedTuple C 0 k is phi l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `top = \m:num. c_famOf (C:A set_core) (\i. c_unit C) (is m)` THEN
  SUBGOAL_THEN `c_inTupleSpace (C:A set_core) 0 k is top` ASSUME_TAC THENL
  [EXPAND_TAC "top" THEN SIMP_TAC[c_inTupleSpace] THEN REPEAT STRIP_TAC THEN
   MATCH_MP_TAC C_FAMOF_MEM_FAMSPACE THEN ASM_SIMP_TAC[c_strictU; c_tg; C_UNIT_MEM_PROP]; ALL_TAC] THEN
  EXISTS_TAC `top:num->A` THEN ASM_REWRITE_TAC[c_isClosedTuple; c_tupleLe; c_famLe; c_subset] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) (c_app C ((phi:(num->A)->num->A) top m) i) (c_prop C)` ASSUME_TAC THENL
  [SUBGOAL_THEN `c_mem (C:A set_core) (c_app C ((phi:(num->A)->num->A) top m) i) (c_strictU C 0)` MP_TAC THENL
   [ASM_MESON_TAC[C_FAMSPACE_APP; c_inTupleSpace; c_mapsTuple]; REWRITE_TAC[c_strictU; c_tg]];
   EXPAND_TAC "top" THEN ASM_SIMP_TAC[C_APP_FAMOF; c_unit; C_MEM_SING] THEN ASM_MESON_TAC[C_MEM_PROP]]);;
let c_accW = new_definition
 `c_accW (C:A set_core) w k is phi <=> ?a. (~(w = 0) ==> c_mem C a (c_tg C w)) /\ c_accTuple C w k is k is phi a`;;
let () = Printf.printf "[ACCESS CHECK] C_ACCW_CLOSED\n%!";;
let C_ACCW_CLOSED = prove
 (`!C w k is phi. SetTheoryCore (C:A set_core) /\ c_accW C w k is phi /\ c_mapsTuple C w k is phi
    ==> ?l. c_isClosedTuple C w k is phi l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `w = 0` THENL
  [ASM_MESON_TAC[C_CLOSEDTUPLE_ZERO]; ASM_MESON_TAC[c_accW; C_CLOSED_OF_ACC]]);;
let () = Printf.printf "[ACCESS CHECK] C_ACCTUPLE_MONO\n%!";;
let C_ACCTUPLE_MONO = prove
 (`!C w k is phi a. c_accTuple (C:A set_core) w k is k is phi a ==> c_monoTuple C w k is phi`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_monoTuple] THEN X_GEN_TAC `x:num->A` THEN X_GEN_TAC `y:num->A` THEN STRIP_TAC THEN
  REWRITE_TAC[c_tupleLe; c_famLe; c_subset] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  MP_TAC (REWRITE_RULE[c_accTuple] (ASSUME `c_accTuple (C:A set_core) w k is k is phi a`)) THEN
  DISCH_THEN (MP_TAC o SPEC `x:num->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (MP_TAC o SPECL [`m:num`; `i:A`; `z:A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `g:A->num#A#A` STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[c_inTup; c_tupleLe; c_famLe; c_subset]);;
let () = Printf.printf "[ACCESS CHECK] C_ACCW_MONO\n%!";;
let C_ACCW_MONO = prove
 (`!C w k is phi. c_accW (C:A set_core) w k is phi ==> c_monoTuple C w k is phi`,
  REWRITE_TAC[c_accW] THEN MESON_TAC[C_ACCTUPLE_MONO]);;

let access_theorems = [
  "C_BT_STRONG_INDUCT", C_BT_STRONG_INDUCT;
  "C_BLEAF_NE_NODE", C_BLEAF_NE_NODE;
  "C_BNODE_INJ", C_BNODE_INJ;
  "C_BFOLD_TREE", C_BFOLD_TREE;
  "C_BFOLD_EXISTS", C_BFOLD_EXISTS;
  "C_BFOLD_UNIQUE", C_BFOLD_UNIQUE;
  "C_BREC_SPEC", C_BREC_SPEC;
  "C_BREC_LEAF", C_BREC_LEAF;
  "C_BREC_NODE", C_BREC_NODE;
  "C_PT_MEM_ACCPATHS", C_PT_MEM_ACCPATHS;
  "C_KPAIR_MEM_ACCPATHS", C_KPAIR_MEM_ACCPATHS;
  "C_ACCPATHS_MEM", C_ACCPATHS_MEM;
  "C_MEM_BINUNION", C_MEM_BINUNION;
  "C_STAGE_LEAF", C_STAGE_LEAF;
  "C_STAGE_NODE", C_STAGE_NODE;
  "C_CODE_LEAF", C_CODE_LEAF;
  "C_CODE_NODE", C_CODE_NODE;
  "C_MEM_CODE_NODE", C_MEM_CODE_NODE;
  "C_CODE_SUB", C_CODE_SUB;
  "C_CODE_CHILDREN", C_CODE_CHILDREN;
  "C_CODE_NODE_NE_EMPTY", C_CODE_NODE_NE_EMPTY;
  "C_STAGE_EQ_OF_CODE", C_STAGE_EQ_OF_CODE;
  "C_EMPTYTUP_MEM", C_EMPTYTUP_MEM;
  "C_UNIONTUP_MEM", C_UNIONTUP_MEM;
  "C_STAGE_MEM", C_STAGE_MEM;
  "C_PICK_TREE", C_PICK_TREE;
  "C_PICK_CODE", C_PICK_CODE;
  "C_MEM_LIMTUP", C_MEM_LIMTUP;
  "C_LIMTUP_MEM", C_LIMTUP_MEM;
  "C_MEM_UNIONTUP", C_MEM_UNIONTUP;
  "C_CLOSED_OF_ACC", C_CLOSED_OF_ACC;
  "C_CLOSEDTUPLE_ZERO", C_CLOSEDTUPLE_ZERO;
  "C_ACCW_CLOSED", C_ACCW_CLOSED;
  "C_ACCTUPLE_MONO", C_ACCTUPLE_MONO;
  "C_ACCW_MONO", C_ACCW_MONO;
  "C_BT_RULES", C_BT_RULES;
  "C_BT_INDUCT", C_BT_INDUCT;
  "C_BT_CASES", C_BT_CASES;
  "C_BFOLD_RULES", C_BFOLD_RULES;
  "C_BFOLD_INDUCT", C_BFOLD_INDUCT;
  "C_BFOLD_CASES", C_BFOLD_CASES;
];;
let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name,th) -> if not (hyp th = []) then failwith ("Open theorem: " ^ name)) access_theorems;
  Printf.printf "ACCESS AUDIT: %d closed theorems; standard HOL axioms only\n%!" (List.length access_theorems);;
