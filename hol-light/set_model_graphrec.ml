(* Recursion from induction: a graph defined by a set-valued family LFP.
   Faithful counterpart of SetModel/GraphRec.lean. *)
let c_recSel = new_definition
 `c_recSel (C:A set_core) g i = if (?v. c_mem C v (c_app C g i)) then @v. c_mem C v (c_app C g i) else c_pt C`;;
let () = Printf.printf "[GRAPHREC CHECK] C_RECSEL_MEM\n%!";;
let C_RECSEL_MEM = prove
 (`!C g i. (?v. c_mem (C:A set_core) v (c_app C g i)) ==> c_mem C (c_recSel C g i) (c_app C g i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[c_recSel] THEN CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[GRAPHREC CHECK] C_PISET_MONO\n%!";;
let C_PISET_MONO = prove
 (`!C a b d. SetTheoryCore (C:A set_core) /\ (!x. c_mem C x a ==> c_subset C (b x) (d x))
    ==> c_subset C (c_piSet C a b) (c_piSet C a d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_subset] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_graph (C:A set_core) (\x. c_app C g x) a = g` (fun th -> ONCE_REWRITE_TAC[GSYM th]) THENL
  [MATCH_MP_TAC C_GRAPH_APP_EQ THEN EXISTS_TAC `b:A->A` THEN ASM_REWRITE_TAC[];
   MATCH_MP_TAC C_GRAPH_MEM_PISET THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
   ASM_MESON_TAC[C_APP_MEM_PISET; c_subset]]);;
let c_gFibre = new_definition
 `c_gFibre (C:A set_core) (dec:A->R->bool) pred bound step s x = c_sep C (bound x)
   (\v. ?d. dec x d /\ ?g. c_mem C g (c_piSet C (pred d) (\j. c_app C s j)) /\ v = step d g)`;;
let c_gStep = new_definition
 `c_gStep (C:A set_core) level u (dec:A->R->bool) pred bound step =
    c_graph C (\s. c_famOf C (\x. c_gFibre C dec pred bound step s x) u) (c_famSpaceIn C (c_tg C level) u)`;;
let c_gGraph = new_definition
 `c_gGraph (C:A set_core) level u (dec:A->R->bool) pred bound step =
    c_lfpFamIn C (c_tg C level) u (c_gStep C level u dec pred bound step)`;;
let () = Printf.printf "[GRAPHREC CHECK] C_APP_GSTEP\n%!";;
let C_APP_GSTEP = prove
 (`!C level u dec pred bound step s. SetTheoryCore (C:A set_core) /\ c_mem C s (c_famSpaceIn C (c_tg C level) u)
    ==> c_app C (c_gStep C level u (dec:A->R->bool) pred bound step) s = c_famOf C (\x. c_gFibre C dec pred bound step s x) u`,
  SIMP_TAC[c_gStep; C_APP_GRAPH]);;
let () = Printf.printf "[GRAPHREC CHECK] C_APP_APP_GSTEP\n%!";;
let C_APP_APP_GSTEP = prove
 (`!C level u dec pred bound step s x. SetTheoryCore (C:A set_core) /\ c_mem C s (c_famSpaceIn C (c_tg C level) u) /\ c_mem C x u
    ==> c_app C (c_app C (c_gStep C level u (dec:A->R->bool) pred bound step) s) x = c_gFibre C dec pred bound step s x`,
  SIMP_TAC[C_APP_GSTEP; C_APP_FAMOF]);;
let () = Printf.printf "[GRAPHREC CHECK] C_MEM_GFIBRE\n%!";;
let C_MEM_GFIBRE = prove
 (`!C dec pred bound step s x v. SetTheoryCore (C:A set_core) ==>
    (c_mem C v (c_gFibre C (dec:A->R->bool) pred bound step s x) <=> c_mem C v (bound x) /\
     ?d. dec x d /\ ?g. c_mem C g (c_piSet C (pred d) (\j. c_app C s j)) /\ v = step d g)`,
  SIMP_TAC[c_gFibre; C_MEM_SEP]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GSTEP_MAPS\n%!";;
let C_GSTEP_MAPS = prove
 (`!C level u dec pred bound step. SetTheoryCore (C:A set_core) /\ (!x. c_mem C x u ==> c_mem C (bound x) (c_tyU C level))
    ==> c_mapsFamIn C (c_tg C level) u (c_gStep C level u (dec:A->R->bool) pred bound step)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_mapsFamIn] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[C_APP_GSTEP] THEN MATCH_MP_TAC C_FAMOF_MEM THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`C:A set_core`; `level:num`] C_SUBSET_CLOSED_TG) THEN ASM_REWRITE_TAC[c_subsetClosed] THEN
  DISCH_THEN (MP_TAC o SPECL [`(bound:A->A) x`; `c_gFibre (C:A set_core) (dec:A->R->bool) pred bound step s x`]) THEN
  ASM_SIMP_TAC[c_gFibre; C_SEP_SUBSET] THEN ASM_MESON_TAC[C_MEM_TYU]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GSTEP_MONO\n%!";;
let C_GSTEP_MONO = prove
 (`!C level u dec pred bound step. SetTheoryCore (C:A set_core) /\ (!x d. c_mem C x u /\ dec x d ==> c_subset C (pred d) u)
    ==> c_monoFamIn C (c_tg C level) u (c_gStep C level u (dec:A->R->bool) pred bound step)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_monoFamIn] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[c_famLe; c_subset] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `v:A` THEN
  ASM_SIMP_TAC[C_APP_APP_GSTEP; C_MEM_GFIBRE] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:R` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:R` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPECL [`C:A set_core`; `(pred:R->A) d`; `\j:A. c_app (C:A set_core) x j`; `\j:A. c_app (C:A set_core) y j`] C_PISET_MONO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
  [ASM_MESON_TAC[c_famLe; c_subset]; REWRITE_TAC[c_subset] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GSTEP_CLOSED\n%!";;
let C_GSTEP_CLOSED = prove
 (`!C level u dec pred bound step. SetTheoryCore (C:A set_core) /\ (!x. c_mem C x u ==> c_mem C (bound x) (c_tyU C level))
    ==> c_isClosedFamIn C (c_tg C level) u (c_gStep C level u (dec:A->R->bool) pred bound step) (c_famOf C bound u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `c_mem (C:A set_core) (c_famOf C bound u) (c_famSpaceIn C (c_tg C level) u)` ASSUME_TAC THENL
  [MATCH_MP_TAC C_FAMOF_MEM THEN ASM_MESON_TAC[C_MEM_TYU];
   ASM_REWRITE_TAC[c_isClosedFamIn; c_famLe; c_subset] THEN ASM_SIMP_TAC[C_APP_APP_GSTEP; C_APP_FAMOF; C_MEM_GFIBRE] THEN MESON_TAC[]]);;
let () = Printf.printf "[GRAPHREC CHECK] C_APP_GGRAPH_EQ\n%!";;
let C_APP_GGRAPH_EQ = prove
 (`!C level u dec pred bound step x. SetTheoryCore (C:A set_core) /\
    (!x. c_mem C x u ==> c_mem C (bound x) (c_tyU C level)) /\
    (!x d. c_mem C x u /\ dec x d ==> c_subset C (pred d) u) /\ c_mem C x u
    ==> c_app C (c_gGraph C level u (dec:A->R->bool) pred bound step) x =
       c_gFibre C dec pred bound step (c_gGraph C level u dec pred bound step) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l. c_isClosedFamIn (C:A set_core) (c_tg C level) u (c_gStep C level u (dec:A->R->bool) pred bound step) l` ASSUME_TAC THENL
  [EXISTS_TAC `c_famOf (C:A set_core) bound u` THEN MATCH_MP_TAC C_GSTEP_CLOSED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c_app (C:A set_core) (c_app C (c_gStep C level u (dec:A->R->bool) pred bound step)
      (c_gGraph C level u dec pred bound step)) x = c_app C (c_gGraph C level u dec pred bound step) x` ASSUME_TAC THENL
  [REWRITE_TAC[c_gGraph] THEN MATCH_MP_TAC C_APP_LFPFAMIN_EQ THEN
   ASM_SIMP_TAC[C_SUBSET_CLOSED_DROP_CLOSED; C_SUBSET_CLOSED_TG; C_EMPTY_MEM_TG; C_GSTEP_MONO; C_GSTEP_MAPS] THEN MATCH_MP_TAC C_GSTEP_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c_app (C:A set_core) (c_app C (c_gStep C level u (dec:A->R->bool) pred bound step)
      (c_gGraph C level u dec pred bound step)) x = c_gFibre C dec pred bound step (c_gGraph C level u dec pred bound step) x` ASSUME_TAC THENL
  [MATCH_MP_TAC C_APP_APP_GSTEP THEN ASM_SIMP_TAC[c_gGraph; C_LFPFAMIN_MEM; C_EMPTY_MEM_TG]; ASM_MESON_TAC[]]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GGRAPH_MEM_BOUND\n%!";;
let C_GGRAPH_MEM_BOUND = prove
 (`!C level u dec pred bound step x v. SetTheoryCore (C:A set_core) /\
    (!x. c_mem C x u ==> c_mem C (bound x) (c_tyU C level)) /\
    (!x d. c_mem C x u /\ dec x d ==> c_subset C (pred d) u) /\ c_mem C x u /\
    c_mem C v (c_app C (c_gGraph C level u (dec:A->R->bool) pred bound step) x) ==> c_mem C v (bound x)`,
  MESON_TAC[C_APP_GGRAPH_EQ; C_MEM_GFIBRE]);;
let c_single = new_definition
 `c_single (C:A set_core) g x <=> (?v. c_mem C v (c_app C g x)) /\
    !v v'. c_mem C v (c_app C g x) /\ c_mem C v' (c_app C g x) ==> v = v'`;;
let c_graphRecKit = new_definition
 `c_graphRecKit (C:A set_core) level u (dec:A->R->bool) pred bound step <=>
   (!x d. c_mem C x u /\ dec x d ==> c_subset C (pred d) u) /\
   (!x. c_mem C x u ==> c_mem C (bound x) (c_tyU C level)) /\
   (!x d g. c_mem C x u /\ dec x d /\ c_mem C g
      (c_piSet C (pred d) (\j. c_app C (c_gGraph C level u dec pred bound step) j)) ==> c_mem C (step d g) (bound x)) /\
   (!x d d'. c_mem C x u /\ dec x d /\ dec x d' ==> d = d' \/
      !v v'. c_mem C v (bound x) /\ c_mem C v' (bound x) ==> v = v') /\
   (!p. (!x. c_mem C x u /\ (?d. dec x d /\ !j. c_mem C j (pred d) ==> p j) ==> p x)
        ==> !x. c_mem C x u ==> p x)`;;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_PRED\n%!";;
let C_GKIT_PRED = prove
 (`!C level u dec pred bound step x d. c_graphRecKit (C:A set_core) level u (dec:A->R->bool) pred bound step /\
    c_mem C x u /\ dec x d ==> c_subset C (pred d) u`, REWRITE_TAC[c_graphRecKit] THEN MESON_TAC[]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_BOUND\n%!";;
let C_GKIT_BOUND = prove
 (`!C level u dec pred bound step x. c_graphRecKit (C:A set_core) level u (dec:A->R->bool) pred bound step /\ c_mem C x u
    ==> c_mem C (bound x) (c_tyU C level)`, REWRITE_TAC[c_graphRecKit] THEN MESON_TAC[]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_STEP\n%!";;
let C_GKIT_STEP = prove
 (`!C level u dec pred bound step x d g. c_graphRecKit (C:A set_core) level u (dec:A->R->bool) pred bound step /\
    c_mem C x u /\ dec x d /\ c_mem C g (c_piSet C (pred d) (\j. c_app C (c_gGraph C level u dec pred bound step) j))
    ==> c_mem C (step d g) (bound x)`, REWRITE_TAC[c_graphRecKit] THEN MESON_TAC[]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_UNIQUE\n%!";;
let C_GKIT_UNIQUE = prove
 (`!C level u dec pred bound step x d d'. c_graphRecKit (C:A set_core) level u (dec:A->R->bool) pred bound step /\
    c_mem C x u /\ dec x d /\ dec x d' ==> d = d' \/
      !v v'. c_mem C v (bound x) /\ c_mem C v' (bound x) ==> v = v'`, REWRITE_TAC[c_graphRecKit] THEN MESON_TAC[]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_INDUCT\n%!";;
let C_GKIT_INDUCT = prove
 (`!C level u dec pred bound step p. c_graphRecKit (C:A set_core) level u (dec:A->R->bool) pred bound step /\
    (!x. c_mem C x u /\ (?d. dec x d /\ !j. c_mem C j (pred d) ==> p j) ==> p x)
    ==> !x. c_mem C x u ==> p x`, REWRITE_TAC[c_graphRecKit] THEN MESON_TAC[]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_GRAPH_EQ\n%!";;
let C_GKIT_GRAPH_EQ = prove
 (`!C level u dec pred bound step x. SetTheoryCore (C:A set_core) /\
    c_graphRecKit C level u (dec:A->R->bool) pred bound step /\ c_mem C x u
    ==> c_app C (c_gGraph C level u dec pred bound step) x = c_gFibre C dec pred bound step (c_gGraph C level u dec pred bound step) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_APP_GGRAPH_EQ THEN ASM_MESON_TAC[C_GKIT_PRED; C_GKIT_BOUND]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_GRAPH_MEM_BOUND\n%!";;
let C_GKIT_GRAPH_MEM_BOUND = prove
 (`!C level u dec pred bound step x v. SetTheoryCore (C:A set_core) /\
    c_graphRecKit C level u (dec:A->R->bool) pred bound step /\ c_mem C x u /\
    c_mem C v (c_app C (c_gGraph C level u dec pred bound step) x) ==> c_mem C v (bound x)`,
  MESON_TAC[C_GKIT_GRAPH_EQ; C_MEM_GFIBRE]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_FIBRE_UNIQUE\n%!";;
let C_GKIT_FIBRE_UNIQUE = prove
 (`!C level u dec pred bound step x d. SetTheoryCore (C:A set_core) /\
    c_graphRecKit C level u (dec:A->R->bool) pred bound step /\ c_mem C x u /\ dec x d /\
    (!j. c_mem C j (pred d) ==> c_single C (c_gGraph C level u dec pred bound step) j)
    ==> !v v'. c_mem C v (c_app C (c_gGraph C level u dec pred bound step) x) /\
       c_mem C v' (c_app C (c_gGraph C level u dec pred bound step) x) ==> v = v'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[C_GKIT_GRAPH_EQ; C_MEM_GFIBRE] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d1:R` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g1:A` STRIP_ASSUME_TAC))))
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d2:R` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g2:A` STRIP_ASSUME_TAC))))) THEN
  ASM_CASES_TAC `(d1:R) = d` THENL
  [UNDISCH_TAC `(d1:R) = d` THEN DISCH_THEN SUBST_ALL_TAC; ASM_MESON_TAC[C_GKIT_UNIQUE]] THEN
  ASM_CASES_TAC `(d2:R) = d` THENL
  [UNDISCH_TAC `(d2:R) = d` THEN DISCH_THEN SUBST_ALL_TAC; ASM_MESON_TAC[C_GKIT_UNIQUE]] THEN
  SUBGOAL_THEN `(g1:A) = g2` ASSUME_TAC THENL
  [MATCH_MP_TAC C_PISET_EXT THEN EXISTS_TAC `C:A set_core` THEN EXISTS_TAC `(pred:R->A) d` THEN
   EXISTS_TAC `\j:A. c_app (C:A set_core) (c_gGraph C level u (dec:A->R->bool) pred bound step) j` THEN
   ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
   ASM_MESON_TAC[c_single; C_APP_MEM_PISET]; ASM_MESON_TAC[]]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_EXU\n%!";;
let C_GKIT_EXU = prove
 (`!C level u dec pred bound step. SetTheoryCore (C:A set_core) /\ c_graphRecKit C level u (dec:A->R->bool) pred bound step
    ==> !x. c_mem C x u ==> c_single C (c_gGraph C level u dec pred bound step) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_GKIT_INDUCT THEN
  EXISTS_TAC `level:num` THEN EXISTS_TAC `dec:A->R->bool` THEN EXISTS_TAC `pred:R->A` THEN
  EXISTS_TAC `bound:A->A` THEN EXISTS_TAC `step:R->A->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `d:R` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `g = c_graph (C:A set_core) (\j. c_recSel C (c_gGraph C level u (dec:A->R->bool) pred bound step) j) (pred d)` THEN
  SUBGOAL_THEN `c_mem (C:A set_core) g (c_piSet C (pred d) (\j. c_app C (c_gGraph C level u (dec:A->R->bool) pred bound step) j))` ASSUME_TAC THENL
  [EXPAND_TAC "g" THEN MATCH_MP_TAC C_GRAPH_MEM_PISET THEN ASM_REWRITE_TAC[] THEN
   ASM_MESON_TAC[c_single; C_RECSEL_MEM]; ALL_TAC] THEN
  REWRITE_TAC[c_single] THEN CONJ_TAC THENL
  [EXISTS_TAC `(step:R->A->A) d g` THEN ASM_SIMP_TAC[C_GKIT_GRAPH_EQ; C_MEM_GFIBRE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[C_GKIT_STEP]; EXISTS_TAC `d:R` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[]];
   MATCH_MP_TAC C_GKIT_FIBRE_UNIQUE THEN EXISTS_TAC `d:R` THEN ASM_REWRITE_TAC[]]);;
let c_recAt = new_definition
 `c_recAt (C:A set_core) level u (dec:A->R->bool) pred bound step x = c_recSel C (c_gGraph C level u dec pred bound step) x`;;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_REC_MEM_GRAPH\n%!";;
let C_GKIT_REC_MEM_GRAPH = prove
 (`!C level u dec pred bound step x. SetTheoryCore (C:A set_core) /\ c_graphRecKit C level u (dec:A->R->bool) pred bound step /\ c_mem C x u
    ==> c_mem C (c_recAt C level u dec pred bound step x) (c_app C (c_gGraph C level u dec pred bound step) x)`,
  REWRITE_TAC[c_recAt] THEN MESON_TAC[C_GKIT_EXU; c_single; C_RECSEL_MEM]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_REC_MEM_BOUND\n%!";;
let C_GKIT_REC_MEM_BOUND = prove
 (`!C level u dec pred bound step x. SetTheoryCore (C:A set_core) /\ c_graphRecKit C level u (dec:A->R->bool) pred bound step /\ c_mem C x u
    ==> c_mem C (c_recAt C level u dec pred bound step x) (bound x)`,
  MESON_TAC[C_GKIT_REC_MEM_GRAPH; C_GKIT_GRAPH_MEM_BOUND]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_RECGRAPH_MEM_PISET\n%!";;
let C_GKIT_RECGRAPH_MEM_PISET = prove
 (`!C level u dec pred bound step x d. SetTheoryCore (C:A set_core) /\ c_graphRecKit C level u (dec:A->R->bool) pred bound step /\ c_mem C x u /\ dec x d
    ==> c_mem C (c_graph C (c_recAt C level u dec pred bound step) (pred d))
      (c_piSet C (pred d) (\j. c_app C (c_gGraph C level u dec pred bound step) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_GRAPH_MEM_PISET THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[C_GKIT_REC_MEM_GRAPH; C_GKIT_PRED; c_subset]);;
let () = Printf.printf "[GRAPHREC CHECK] C_GKIT_REC_EQ\n%!";;
let C_GKIT_REC_EQ = prove
 (`!C level u dec pred bound step x d. SetTheoryCore (C:A set_core) /\ c_graphRecKit C level u (dec:A->R->bool) pred bound step /\ c_mem C x u /\ dec x d
    ==> c_recAt C level u dec pred bound step x = step d (c_graph C (c_recAt C level u dec pred bound step) (pred d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core) ((step:R->A->A) d (c_graph C (c_recAt C level u (dec:A->R->bool) pred bound step) (pred d)))
    (c_app C (c_gGraph C level u dec pred bound step) x)` ASSUME_TAC THENL
  [ASM_SIMP_TAC[C_GKIT_GRAPH_EQ; C_MEM_GFIBRE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[C_GKIT_STEP; C_GKIT_RECGRAPH_MEM_PISET]; EXISTS_TAC `d:R` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `c_graph (C:A set_core) (c_recAt C level u (dec:A->R->bool) pred bound step) (pred d)` THEN ASM_MESON_TAC[C_GKIT_RECGRAPH_MEM_PISET]];
   ASM_MESON_TAC[C_GKIT_EXU; c_single; C_GKIT_REC_MEM_GRAPH]]);;
let C_GKIT_UNIQUE_OF_DEC = prove
 (`!C u dec bound. (!x d d'. c_mem (C:A set_core) x u /\ (dec:A->R->bool) x d /\ dec x d' ==> d = d')
   ==> !x d d'. c_mem C x u /\ dec x d /\ dec x d' ==> d = d' \/
      !v v'. c_mem C v (bound x) /\ c_mem C v' (bound x) ==> v = v'`, MESON_TAC[]);;
let C_GKIT_UNIQUE_OF_PROP = prove
 (`!C u dec bound. SetTheoryCore (C:A set_core) /\ (!x. c_mem C x u ==> c_mem C (bound x) (c_tyU C 0))
   ==> !x d d'. c_mem C x u /\ (dec:A->R->bool) x d /\ dec x d' ==> d = d' \/
      !v v'. c_mem C v (bound x) /\ c_mem C v' (bound x) ==> v = v'`,
  REWRITE_TAC[C_TYU_ZERO] THEN MESON_TAC[C_MEM_PROP]);;

let graphrec_theorems = [
  "C_RECSEL_MEM", C_RECSEL_MEM;
  "C_PISET_MONO", C_PISET_MONO;
  "C_APP_GSTEP", C_APP_GSTEP;
  "C_APP_APP_GSTEP", C_APP_APP_GSTEP;
  "C_MEM_GFIBRE", C_MEM_GFIBRE;
  "C_GSTEP_MAPS", C_GSTEP_MAPS;
  "C_GSTEP_MONO", C_GSTEP_MONO;
  "C_GSTEP_CLOSED", C_GSTEP_CLOSED;
  "C_APP_GGRAPH_EQ", C_APP_GGRAPH_EQ;
  "C_GGRAPH_MEM_BOUND", C_GGRAPH_MEM_BOUND;
  "C_GKIT_PRED", C_GKIT_PRED;
  "C_GKIT_BOUND", C_GKIT_BOUND;
  "C_GKIT_STEP", C_GKIT_STEP;
  "C_GKIT_UNIQUE", C_GKIT_UNIQUE;
  "C_GKIT_INDUCT", C_GKIT_INDUCT;
  "C_GKIT_GRAPH_EQ", C_GKIT_GRAPH_EQ;
  "C_GKIT_GRAPH_MEM_BOUND", C_GKIT_GRAPH_MEM_BOUND;
  "C_GKIT_FIBRE_UNIQUE", C_GKIT_FIBRE_UNIQUE;
  "C_GKIT_EXU", C_GKIT_EXU;
  "C_GKIT_REC_MEM_GRAPH", C_GKIT_REC_MEM_GRAPH;
  "C_GKIT_REC_MEM_BOUND", C_GKIT_REC_MEM_BOUND;
  "C_GKIT_RECGRAPH_MEM_PISET", C_GKIT_RECGRAPH_MEM_PISET;
  "C_GKIT_REC_EQ", C_GKIT_REC_EQ;
  "C_GKIT_UNIQUE_OF_DEC", C_GKIT_UNIQUE_OF_DEC;
  "C_GKIT_UNIQUE_OF_PROP", C_GKIT_UNIQUE_OF_PROP;
];;
let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name,th) -> if not (hyp th = []) then failwith ("Open theorem: " ^ name)) graphrec_theorems;
  Printf.printf "GRAPHREC AUDIT: %d closed theorems; standard HOL axioms only\n%!" (List.length graphrec_theorems);;
