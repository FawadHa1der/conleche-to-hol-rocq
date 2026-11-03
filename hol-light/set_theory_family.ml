(* Set-valued family least fixed points, pinned upstream Derive/LfpFam.lean.
   Strict universes are not closed under arbitrary subsets: dropTo is essential. *)
let c_subset = new_definition
 `c_subset (C:A set_core) a b <=> !x. c_mem C x a ==> c_mem C x b`;;
let () = Printf.printf "[FAMILY CHECK] C_SUBSET_REFL\n%!";;
let C_SUBSET_REFL = prove (`!C a. c_subset (C:A set_core) a a`, REWRITE_TAC[c_subset]);;
let () = Printf.printf "[FAMILY CHECK] C_SUBSET_TRANS\n%!";;
let C_SUBSET_TRANS = prove
 (`!C a b d. c_subset (C:A set_core) a b /\ c_subset C b d ==> c_subset C a d`,
  REWRITE_TAC[c_subset] THEN MESON_TAC[]);;
let () = Printf.printf "[FAMILY CHECK] C_SUBSET_ANTISYM\n%!";;
let C_SUBSET_ANTISYM = prove
 (`!C a b. SetTheoryCore (C:A set_core) /\ c_subset C a b /\ c_subset C b a ==> a = b`,
  REWRITE_TAC[c_subset] THEN MESON_TAC[C_EXT]);;
let () = Printf.printf "[FAMILY CHECK] C_EMPTY_SUBSET\n%!";;
let C_EMPTY_SUBSET = prove
 (`!C a. SetTheoryCore (C:A set_core) ==> c_subset C (c_empty C) a`,
  SIMP_TAC[c_subset; C_NOT_MEM_EMPTY]);;
let () = Printf.printf "[FAMILY CHECK] C_SEP_SUBSET\n%!";;
let C_SEP_SUBSET = prove
 (`!C a p. SetTheoryCore (C:A set_core) ==> c_subset C (c_sep C a p) a`,
  SIMP_TAC[c_subset; C_MEM_SEP]);;
let () = Printf.printf "[FAMILY CHECK] C_EMPTY_MEM_STRICTU\n%!";;
let C_EMPTY_MEM_STRICTU = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_mem C (c_empty C) (c_strictU C n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_strictU] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[C_EMPTY_MEM_TG; C_MEM_SEP; C_STRICT_EMPTY]);;
let c_subsetClosed = new_definition
 `c_subsetClosed (C:A set_core) k <=> !a b. c_mem C a k /\ c_subset C b a ==> c_mem C b k`;;
let c_dropClosed = new_definition
 `c_dropClosed (C:A set_core) k <=> !z s y.
    c_mem C z k /\ c_subset C s z /\ ~(c_mem C s k) /\ c_mem C y k /\ c_subset C y s
    ==> y = c_empty C`;;
let () = Printf.printf "[FAMILY CHECK] C_SUBSET_CLOSED_DROP_CLOSED\n%!";;
let C_SUBSET_CLOSED_DROP_CLOSED = prove
 (`!C k. c_subsetClosed (C:A set_core) k ==> c_dropClosed C k`,
  REWRITE_TAC[c_subsetClosed; c_dropClosed] THEN MESON_TAC[]);;
let () = Printf.printf "[FAMILY CHECK] C_SUBSET_CLOSED_TG\n%!";;
let C_SUBSET_CLOSED_TG = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_subsetClosed C (c_tg C n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `n = 0` THENL
  [ASM_SIMP_TAC[c_subsetClosed; c_tg; C_MEM_PROP; c_subset] THEN MESON_TAC[];
   REWRITE_TAC[c_subsetClosed; c_subset] THEN ASM_MESON_TAC[C_TG_SUBSET_MEM; C_TG_POS]]);;
let () = Printf.printf "[FAMILY CHECK] C_EQ_PT_OF_SUBSET_PT\n%!";;
let C_EQ_PT_OF_SUBSET_PT = prove
 (`!C a x. SetTheoryCore (C:A set_core) /\ c_subset C a (c_pt C) /\ c_mem C x a ==> a = c_pt C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_SUBSET_ANTISYM THEN
  EXISTS_TAC `C:A set_core` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[c_subset] THEN ASM_MESON_TAC[c_subset; C_PT_SUBSINGLETON]);;
let () = Printf.printf "[FAMILY CHECK] C_STRICTU_DROP_CLOSED\n%!";;
let C_STRICTU_DROP_CLOSED = prove
 (`!C n. SetTheoryCore (C:A set_core) ==> c_dropClosed C (c_strictU C n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `n = 0` THENL
  [ASM_SIMP_TAC[c_strictU; C_SUBSET_CLOSED_DROP_CLOSED; C_SUBSET_CLOSED_TG];
   REWRITE_TAC[c_dropClosed] THEN REPEAT GEN_TAC THEN
   ASM_SIMP_TAC[C_MEM_STRICTU_POS; C_STRICT] THEN STRIP_TAC THEN
   SUBGOAL_THEN `(s:A) = c_pt C` ASSUME_TAC THENL
   [ASM_MESON_TAC[C_SUBSET_CLOSED_TG; c_subsetClosed; c_subset];
    MATCH_MP_TAC C_SUBSET_ANTISYM THEN EXISTS_TAC `C:A set_core` THEN
    ASM_SIMP_TAC[C_EMPTY_SUBSET] THEN REWRITE_TAC[c_subset] THEN
    ASM_MESON_TAC[C_EQ_PT_OF_SUBSET_PT]]]);;
let c_dropTo = new_definition
 `c_dropTo (C:A set_core) k s = if c_mem C s k then s else c_empty C`;;
let () = Printf.printf "[FAMILY CHECK] C_DROPTO_OF_MEM\n%!";;
let C_DROPTO_OF_MEM = prove
 (`!C k s. c_mem (C:A set_core) s k ==> c_dropTo C k s = s`, SIMP_TAC[c_dropTo]);;
let () = Printf.printf "[FAMILY CHECK] C_DROPTO_MEM\n%!";;
let C_DROPTO_MEM = prove
 (`!C k s. c_mem (C:A set_core) (c_empty C) k ==> c_mem C (c_dropTo C k s) k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_dropTo] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[FAMILY CHECK] C_DROPTO_SUBSET\n%!";;
let C_DROPTO_SUBSET = prove
 (`!C k s. SetTheoryCore (C:A set_core) ==> c_subset C (c_dropTo C k s) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_dropTo] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[C_SUBSET_REFL; C_EMPTY_SUBSET]);;
let () = Printf.printf "[FAMILY CHECK] C_SUBSET_DROPTO\n%!";;
let C_SUBSET_DROPTO = prove
 (`!C k z s y. c_dropClosed (C:A set_core) k /\ c_mem C z k /\ c_subset C s z /\
    c_mem C y k /\ c_subset C y s ==> c_subset C y (c_dropTo C k s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_dropTo] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[c_dropClosed; C_SUBSET_REFL]);;
let c_famLe = new_definition
 `c_famLe (C:A set_core) i x y <=> !j. c_mem C j i ==> c_subset C (c_app C x j) (c_app C y j)`;;
let () = Printf.printf "[FAMILY CHECK] C_FAMLE_REFL\n%!";;
let C_FAMLE_REFL = prove
 (`!C i x. c_famLe (C:A set_core) i x x`, SIMP_TAC[c_famLe; C_SUBSET_REFL]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMLE_TRANS\n%!";;
let C_FAMLE_TRANS = prove
 (`!C i x y z. c_famLe (C:A set_core) i x y /\ c_famLe C i y z ==> c_famLe C i x z`,
  REWRITE_TAC[c_famLe] THEN MESON_TAC[C_SUBSET_TRANS]);;
let c_famSpaceIn = new_definition
 `c_famSpaceIn (C:A set_core) k i = if (?j. c_mem C j i) then c_piSet C i (\j. k) else c_unit C`;;
let c_famOf = new_definition
 `c_famOf (C:A set_core) g i = if (?j. c_mem C j i) then c_graph C g i else c_pt C`;;
let () = Printf.printf "[FAMILY CHECK] C_APP_FAMOF\n%!";;
let C_APP_FAMOF = prove
 (`!C g i j. SetTheoryCore (C:A set_core) /\ c_mem C j i ==> c_app C (c_famOf C g i) j = g j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_famOf] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[C_APP_GRAPH]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMOF_CONGR\n%!";;
let C_FAMOF_CONGR = prove
 (`!C g h i. SetTheoryCore (C:A set_core) /\ (!j. c_mem C j i ==> g j = h j)
    ==> c_famOf C g i = c_famOf C h i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_famOf] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[C_GRAPH_CONGR]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMSPACEIN_APP\n%!";;
let C_FAMSPACEIN_APP = prove
 (`!C k i x j. SetTheoryCore (C:A set_core) /\ c_mem C x (c_famSpaceIn C k i) /\ c_mem C j i
    ==> c_mem C (c_app C x j) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_famSpaceIn] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[C_APP_MEM_PISET]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMOF_APP_EQ\n%!";;
let C_FAMOF_APP_EQ = prove
 (`!C k i x. SetTheoryCore (C:A set_core) /\ c_mem C x (c_famSpaceIn C k i)
    ==> c_famOf C (\j. c_app C x j) i = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_famSpaceIn; c_famOf] THEN
  COND_CASES_TAC THENL
  [MESON_TAC[C_GRAPH_APP_EQ]; STRIP_TAC THEN ASM_MESON_TAC[c_unit; C_MEM_SING]]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMSPACEIN_EXT\n%!";;
let C_FAMSPACEIN_EXT = prove
 (`!C k i x y. SetTheoryCore (C:A set_core) /\ c_mem C x (c_famSpaceIn C k i) /\
    c_mem C y (c_famSpaceIn C k i) /\ (!j. c_mem C j i ==> c_app C x j = c_app C y j) ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_famOf (C:A set_core) (\j. c_app C x j) i = c_famOf C (\j. c_app C y j) i` MP_TAC THENL
  [MATCH_MP_TAC C_FAMOF_CONGR THEN ASM_REWRITE_TAC[];
   ASM_MESON_TAC[C_FAMOF_APP_EQ]]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMOF_MEM\n%!";;
let C_FAMOF_MEM = prove
 (`!C k i g. SetTheoryCore (C:A set_core) /\ (!j. c_mem C j i ==> c_mem C (g j) k)
    ==> c_mem C (c_famOf C g i) (c_famSpaceIn C k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_famOf; c_famSpaceIn] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[c_unit; C_MEM_SING; C_GRAPH_MEM_PISET]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMSPACEIN_MONO\n%!";;
let C_FAMSPACEIN_MONO = prove
 (`!C k d i. SetTheoryCore (C:A set_core) /\ c_subset C k d
    ==> c_subset C (c_famSpaceIn C k i) (c_famSpaceIn C d i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_subset] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_famOf (C:A set_core) (\j. c_app C x j) i = x` (fun th -> ONCE_REWRITE_TAC[GSYM th]) THENL
  [ASM_MESON_TAC[C_FAMOF_APP_EQ]; MATCH_MP_TAC C_FAMOF_MEM THEN
   ASM_MESON_TAC[c_subset; C_FAMSPACEIN_APP]]);;
let c_isClosedFamIn = new_definition
 `c_isClosedFamIn (C:A set_core) k i f x <=> c_mem C x (c_famSpaceIn C k i) /\ c_famLe C i (c_app C f x) x`;;
let c_monoFamIn = new_definition
 `c_monoFamIn (C:A set_core) k i f <=> !x y. c_mem C x (c_famSpaceIn C k i) /\
   c_mem C y (c_famSpaceIn C k i) /\ c_famLe C i x y ==> c_famLe C i (c_app C f x) (c_app C f y)`;;
let c_mapsFamIn = new_definition
 `c_mapsFamIn (C:A set_core) k i f <=> !x. c_mem C x (c_famSpaceIn C k i) ==> c_mem C (c_app C f x) (c_famSpaceIn C k i)`;;
let c_lfpFamIn = new_definition
 `c_lfpFamIn (C:A set_core) k i f =
    if (?l. c_isClosedFamIn C k i f l) then
      c_famOf C (\j. c_dropTo C k (c_sep C (c_app C (@l. c_isClosedFamIn C k i f l) j)
        (\x. !y. c_isClosedFamIn C k i f y ==> c_mem C x (c_app C y j)))) i
    else c_famOf C (\j. c_empty C) i`;;
let () = Printf.printf "[FAMILY CHECK] C_FORALL_OF_MEM_APP_LFPFAMIN\n%!";;
let C_FORALL_OF_MEM_APP_LFPFAMIN = prove
 (`!C k i f j x. SetTheoryCore (C:A set_core) /\ (?l. c_isClosedFamIn C k i f l) /\
    c_mem C j i /\ c_mem C x (c_app C (c_lfpFamIn C k i f) j)
    ==> !y. c_isClosedFamIn C k i f y ==> c_mem C x (c_app C y j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l. c_isClosedFamIn (C:A set_core) k i f l` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `c_mem (C:A set_core) x (c_app C (c_lfpFamIn C k i f) j)` THEN
  ASM_SIMP_TAC[c_lfpFamIn; C_APP_FAMOF; c_dropTo] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[C_NOT_MEM_EMPTY; C_MEM_SEP] THEN MESON_TAC[]);;
let () = Printf.printf "[FAMILY CHECK] C_SUBSET_APP_LFPFAMIN\n%!";;
let C_SUBSET_APP_LFPFAMIN = prove
 (`!C k i f j y. SetTheoryCore (C:A set_core) /\ c_dropClosed C k /\
    (?l. c_isClosedFamIn C k i f l) /\ c_mem C j i /\ c_mem C y k /\
    (!x. c_isClosedFamIn C k i f x ==> c_subset C y (c_app C x j))
    ==> c_subset C y (c_app C (c_lfpFamIn C k i f) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l. c_isClosedFamIn (C:A set_core) k i f l` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c_isClosedFamIn (C:A set_core) k i f (@l. c_isClosedFamIn C k i f l)` ASSUME_TAC THENL
  [CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[c_lfpFamIn; C_APP_FAMOF] THEN
  MATCH_MP_TAC C_SUBSET_DROPTO THEN
  EXISTS_TAC `c_app (C:A set_core) (@l. c_isClosedFamIn C k i f l) j` THEN
  ASM_SIMP_TAC[C_SEP_SUBSET] THEN CONJ_TAC THENL
  [ASM_MESON_TAC[C_FAMSPACEIN_APP; c_isClosedFamIn];
   ASM_SIMP_TAC[c_subset; C_MEM_SEP] THEN ASM_MESON_TAC[c_subset]]);;
let () = Printf.printf "[FAMILY CHECK] C_LFPFAMIN_LE\n%!";;
let C_LFPFAMIN_LE = prove
 (`!C k i f x. SetTheoryCore (C:A set_core) /\ c_isClosedFamIn C k i f x
    ==> c_famLe C i (c_lfpFamIn C k i f) x`,
  REWRITE_TAC[c_famLe; c_subset] THEN MESON_TAC[C_FORALL_OF_MEM_APP_LFPFAMIN]);;
let () = Printf.printf "[FAMILY CHECK] C_LFPFAMIN_MEM\n%!";;
let C_LFPFAMIN_MEM = prove
 (`!C k i f. SetTheoryCore (C:A set_core) /\ c_mem C (c_empty C) k
    ==> c_mem C (c_lfpFamIn C k i f) (c_famSpaceIn C k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_lfpFamIn] THEN COND_CASES_TAC THEN
  MATCH_MP_TAC C_FAMOF_MEM THEN ASM_SIMP_TAC[C_DROPTO_MEM]);;
let () = Printf.printf "[FAMILY CHECK] C_LFPFAMIN_CLOSED\n%!";;
let C_LFPFAMIN_CLOSED = prove
 (`!C k i f. SetTheoryCore (C:A set_core) /\ c_dropClosed C k /\ c_mem C (c_empty C) k /\
    (?l. c_isClosedFamIn C k i f l) /\ c_monoFamIn C k i f /\ c_mapsFamIn C k i f
    ==> c_famLe C i (c_app C f (c_lfpFamIn C k i f)) (c_lfpFamIn C k i f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l. c_isClosedFamIn (C:A set_core) k i f l` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN REWRITE_TAC[c_famLe] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC C_SUBSET_APP_LFPFAMIN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [ASM_MESON_TAC[C_FAMSPACEIN_APP; c_mapsFamIn; C_LFPFAMIN_MEM];
   X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_SUBSET_TRANS THEN
   EXISTS_TAC `c_app (C:A set_core) (c_app C f x) j` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[c_monoFamIn; C_LFPFAMIN_MEM; c_isClosedFamIn; C_LFPFAMIN_LE; c_famLe];
    ASM_MESON_TAC[c_isClosedFamIn; c_famLe]]]);;
let () = Printf.printf "[FAMILY CHECK] C_LFPFAMIN_FIXED\n%!";;
let C_LFPFAMIN_FIXED = prove
 (`!C k i f. SetTheoryCore (C:A set_core) /\ c_dropClosed C k /\ c_mem C (c_empty C) k /\
    (?l. c_isClosedFamIn C k i f l) /\ c_monoFamIn C k i f /\ c_mapsFamIn C k i f
    ==> c_famLe C i (c_lfpFamIn C k i f) (c_app C f (c_lfpFamIn C k i f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_LFPFAMIN_LE THEN
  ASM_REWRITE_TAC[c_isClosedFamIn] THEN
  ASM_MESON_TAC[C_LFPFAMIN_MEM; C_LFPFAMIN_CLOSED; c_monoFamIn; c_mapsFamIn]);;
let () = Printf.printf "[FAMILY CHECK] C_APP_LFPFAMIN_EQ\n%!";;
let C_APP_LFPFAMIN_EQ = prove
 (`!C k i f j. SetTheoryCore (C:A set_core) /\ c_dropClosed C k /\ c_mem C (c_empty C) k /\
    (?l. c_isClosedFamIn C k i f l) /\ c_monoFamIn C k i f /\ c_mapsFamIn C k i f /\ c_mem C j i
    ==> c_app C (c_app C f (c_lfpFamIn C k i f)) j = c_app C (c_lfpFamIn C k i f) j`,
  MESON_TAC[C_SUBSET_ANTISYM; C_LFPFAMIN_CLOSED; C_LFPFAMIN_FIXED; c_famLe]);;
let c_famSpace = new_definition
 `c_famSpace (C:A set_core) w i = c_famSpaceIn C (c_strictU C w) i`;;
let c_lfpFamSet = new_definition
 `c_lfpFamSet (C:A set_core) w i f = c_lfpFamIn C (c_strictU C w) i f`;;
let () = Printf.printf "[FAMILY CHECK] C_FAMSPACE_APP\n%!";;
let C_FAMSPACE_APP = prove
 (`!C w i x j. SetTheoryCore (C:A set_core) /\ c_mem C x (c_famSpace C w i) /\ c_mem C j i
    ==> c_mem C (c_app C x j) (c_strictU C w)`,
  REWRITE_TAC[c_famSpace] THEN MESON_TAC[C_FAMSPACEIN_APP]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMSPACE_APP_TYU\n%!";;
let C_FAMSPACE_APP_TYU = prove
 (`!C w i x j. SetTheoryCore (C:A set_core) /\ c_mem C x (c_famSpace C w i) /\ c_mem C j i
    ==> c_mem C (c_app C x j) (c_tyU C w)`, MESON_TAC[C_FAMSPACE_APP; C_STRICTU_SUBSET_TYU]);;
let () = Printf.printf "[FAMILY CHECK] C_FAMOF_MEM_FAMSPACE\n%!";;
let C_FAMOF_MEM_FAMSPACE = prove
 (`!C w i g. SetTheoryCore (C:A set_core) /\ (!j. c_mem C j i ==> c_mem C (g j) (c_strictU C w))
    ==> c_mem C (c_famOf C g i) (c_famSpace C w i)`,
  REWRITE_TAC[c_famSpace] THEN MESON_TAC[C_FAMOF_MEM]);;
let () = Printf.printf "[FAMILY CHECK] C_LFPFAMSET_MEM\n%!";;
let C_LFPFAMSET_MEM = prove
 (`!C w i f. SetTheoryCore (C:A set_core) ==> c_mem C (c_lfpFamSet C w i f) (c_famSpace C w i)`,
  SIMP_TAC[c_lfpFamSet; c_famSpace; C_LFPFAMIN_MEM; C_EMPTY_MEM_STRICTU]);;
let C_FAMSPACE_SUBSET_TYU = prove
 (`!C w i. SetTheoryCore (C:A set_core)
    ==> c_subset C (c_famSpace C w i) (c_famSpaceIn C (c_tyU C w) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c_famSpace] THEN
  MATCH_MP_TAC C_FAMSPACEIN_MONO THEN ASM_REWRITE_TAC[c_subset] THEN ASM_MESON_TAC[C_STRICTU_SUBSET_TYU]);;
let C_MEM_FAMUNION = prove
 (`!C a g z. SetTheoryCore (C:A set_core) ==>
   (c_mem C z (c_union C (c_image C g a)) <=> ?x. c_mem C x a /\ c_mem C z (g x))`,
  SIMP_TAC[C_MEM_UNION; C_MEM_IMAGE] THEN MESON_TAC[]);;
let () = Printf.printf "[FAMILY CHECK] C_STRICTU_FAMUNION_MEM\n%!";;
let C_STRICTU_FAMUNION_MEM = prove
 (`!C w a g. SetTheoryCore (C:A set_core) /\ ~(w = 0) /\ c_mem C a (c_tg C w) /\
    (!x. c_mem C x a ==> c_mem C (g x) (c_strictU C w))
    ==> c_mem C (c_union C (c_image C g a)) (c_strictU C w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[C_MEM_STRICTU_POS] THEN CONJ_TAC THENL
  [MATCH_MP_TAC C_TG_UNION_MEM THEN ASM_SIMP_TAC[C_TG_POS] THEN
   MATCH_MP_TAC C_TG_IMAGE_MEM THEN ASM_SIMP_TAC[C_TG_POS] THEN ASM_MESON_TAC[C_MEM_STRICTU_POS];
   REWRITE_TAC[C_STRICT] THEN CONJ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `c_mem (C:A set_core) (c_ptTag C) (c_union C (c_image C g a))` MP_TAC THENL
    [ASM_MESON_TAC[C_PT_INHABITED]; ALL_TAC] THEN
    ASM_SIMP_TAC[C_MEM_FAMUNION] THEN DISCH_THEN (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `c_subset (C:A set_core) ((g:A->A) y) (c_pt C)` ASSUME_TAC THENL
    [REWRITE_TAC[c_subset] THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
     SUBGOAL_THEN `c_mem (C:A set_core) z (c_union C (c_image C g a))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[C_MEM_FAMUNION] THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:A->A) y = c_pt C` ASSUME_TAC THENL
    [MATCH_MP_TAC C_EQ_PT_OF_SUBSET_PT THEN EXISTS_TAC `c_ptTag (C:A set_core)` THEN ASM_REWRITE_TAC[];
     ASM_MESON_TAC[C_MEM_STRICTU_POS; C_STRICT]];
    ASM_SIMP_TAC[C_MEM_FAMUNION] THEN
    DISCH_THEN (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN ASM_MESON_TAC[C_MEM_STRICTU_POS; C_STRICT]]]);;

let family_theorems = [
  "C_SUBSET_REFL", C_SUBSET_REFL;
  "C_SUBSET_TRANS", C_SUBSET_TRANS;
  "C_SUBSET_ANTISYM", C_SUBSET_ANTISYM;
  "C_EMPTY_SUBSET", C_EMPTY_SUBSET;
  "C_SEP_SUBSET", C_SEP_SUBSET;
  "C_EMPTY_MEM_STRICTU", C_EMPTY_MEM_STRICTU;
  "C_SUBSET_CLOSED_DROP_CLOSED", C_SUBSET_CLOSED_DROP_CLOSED;
  "C_SUBSET_CLOSED_TG", C_SUBSET_CLOSED_TG;
  "C_EQ_PT_OF_SUBSET_PT", C_EQ_PT_OF_SUBSET_PT;
  "C_STRICTU_DROP_CLOSED", C_STRICTU_DROP_CLOSED;
  "C_DROPTO_OF_MEM", C_DROPTO_OF_MEM;
  "C_DROPTO_MEM", C_DROPTO_MEM;
  "C_DROPTO_SUBSET", C_DROPTO_SUBSET;
  "C_SUBSET_DROPTO", C_SUBSET_DROPTO;
  "C_FAMLE_REFL", C_FAMLE_REFL;
  "C_FAMLE_TRANS", C_FAMLE_TRANS;
  "C_APP_FAMOF", C_APP_FAMOF;
  "C_FAMOF_CONGR", C_FAMOF_CONGR;
  "C_FAMSPACEIN_APP", C_FAMSPACEIN_APP;
  "C_FAMOF_APP_EQ", C_FAMOF_APP_EQ;
  "C_FAMSPACEIN_EXT", C_FAMSPACEIN_EXT;
  "C_FAMOF_MEM", C_FAMOF_MEM;
  "C_FAMSPACEIN_MONO", C_FAMSPACEIN_MONO;
  "C_FORALL_OF_MEM_APP_LFPFAMIN", C_FORALL_OF_MEM_APP_LFPFAMIN;
  "C_SUBSET_APP_LFPFAMIN", C_SUBSET_APP_LFPFAMIN;
  "C_LFPFAMIN_LE", C_LFPFAMIN_LE;
  "C_LFPFAMIN_MEM", C_LFPFAMIN_MEM;
  "C_LFPFAMIN_CLOSED", C_LFPFAMIN_CLOSED;
  "C_LFPFAMIN_FIXED", C_LFPFAMIN_FIXED;
  "C_APP_LFPFAMIN_EQ", C_APP_LFPFAMIN_EQ;
  "C_FAMSPACE_APP", C_FAMSPACE_APP;
  "C_FAMSPACE_APP_TYU", C_FAMSPACE_APP_TYU;
  "C_FAMOF_MEM_FAMSPACE", C_FAMOF_MEM_FAMSPACE;
  "C_LFPFAMSET_MEM", C_LFPFAMSET_MEM;
  "C_FAMSPACE_SUBSET_TYU", C_FAMSPACE_SUBSET_TYU;
  "C_MEM_FAMUNION", C_MEM_FAMUNION;
  "C_STRICTU_FAMUNION_MEM", C_STRICTU_FAMUNION_MEM;
];;
let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name,th) -> if not (hyp th = []) then failwith ("Open theorem: " ^ name)) family_theorems;
  Printf.printf "FAMILY AUDIT: %d closed theorems; standard HOL axioms only\n%!" (List.length family_theorems);;
