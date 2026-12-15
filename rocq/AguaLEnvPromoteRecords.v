(** Allocating and filling the generated promotion records. Follow each
    call with its actual returned words. The fresh range from pci_mk covers
    the header and each tag's remaining fixed fields. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLEnvPromoteStores AguaLEnvPromoteFlow AguaLEnvPromoteRules AguaCheckerSourceProgram
  AguaCheckerSourcePart038 AguaCheckerSourcePart041 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteRecords.

Lemma pci_mk_code : lookup AguaCheckerSourceProgram "pci_mk" = Some AguaCheckerSourceFn1241.
Proof. reflexivity. Qed.

Lemma promote_caps_code : lookup AguaCheckerSourceProgram "promote_caps" = Some AguaCheckerSourceFn1335.
Proof. reflexivity. Qed.

Lemma promote_proj_table_code : lookup AguaCheckerSourceProgram "promote_proj_table" = Some AguaCheckerSourceFn1352.
Proof. reflexivity. Qed.

Lemma pci_plain_code : lookup AguaCheckerSourceProgram "pci_plain" = Some AguaCheckerSourceFn1242.
Proof. reflexivity. Qed.

Lemma pci_ctor_code : lookup AguaCheckerSourceProgram "pci_ctor" = Some AguaCheckerSourceFn1238.
Proof. reflexivity. Qed.

Lemma pci_defn_code : lookup AguaCheckerSourceProgram "pci_defn" = Some AguaCheckerSourceFn1239.
Proof. reflexivity. Qed.

Lemma pci_ind_code : lookup AguaCheckerSourceProgram "pci_ind" = Some AguaCheckerSourceFn1240.
Proof. reflexivity. Qed.

Lemma pci_rec_code : lookup AguaCheckerSourceProgram "pci_rec" = Some AguaCheckerSourceFn1243.
Proof. reflexivity. Qed.

Lemma u5 : U (W 5) = 5. Proof. reflexivity. Qed.

Lemma u7 : U (W 7) = 7. Proof. reflexivity. Qed.

Lemma u8 : U (W 8) = 8. Proof. reflexivity. Qed.

Lemma u9 : U (W 9) = 9. Proof. reflexivity. Qed.

Lemma u13 : U (W 13) = 13. Proof. reflexivity. Qed.

Lemma u15 : U (W 15) = 15. Proof. reflexivity. Qed.

Lemma u20 : U (W 20) = 20. Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram U W add invoke run.

Local Ltac next_body H :=
  cbn [step evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma pci_mk old fuel p size nm q len ty s values t :
  Keep old (heap s) -> 5 <= U size ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "pci_mk" [p;size;nm;q;len;ty] s = Ok (values,t) ->
  Keep old (heap t) /\ Room old (hd (W 0) values) (U size).
Proof.
  intros K0 Size Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pci_mk_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1241 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [size] (heap s))
    as [[base m1]|err] eqn:Run1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd1" [p] m1)
    as [[tag m2]|err] eqn:Run2; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr1" [hd (W 0) base;hd (W 0) tag] m2)
    as [[tags m3]|err] eqn:Run3; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "cv_wr"
    [add (hd (W 0) base) (W 1);nm;q;len;ty] m3)
    as [[writes m4]|err] eqn:Run4; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  destruct (alloc old k _ (State (heap s) (localsInit [])) _ _
    K0 (from_run _ _ _ _ _ _ Run1)) as [K1 Space].
  pose proof (preserved old k "erec_rd1" _ (State m1 (localsInit [])) _ _
    eq_refl K1 (from_run _ _ _ _ _ _ Run2)) as K2.
  assert (Tag : Room old (hd (W 0) base) 1) by (unfold Room in Space |- *; lia).
  pose proof (erec_wr1 old k _ _ (State m2 (localsInit [])) _ _
    K2 Tag (from_run _ _ _ _ _ _ Run3)) as K3.
  assert (Header : Room old (add (hd (W 0) base) (W 1)) 4).
  { apply (offset old _ _ 1 4 Space); lia. }
  pose proof (cv_wr old k _ _ _ _ _ (State m3 (localsInit [])) _ _
    K3 Header (from_run _ _ _ _ _ _ Run4)) as K4.
  exact (conj K4 Space).
Qed.

Lemma promote_caps old fuel f src d s values t :
  Keep old (heap s) -> Room old d 15 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_caps" [f;src;d] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K0 Space Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ promote_caps_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1335 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "caps_parts" [f;src] (heap s))
    as [[fields m1]|err] eqn:Run1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_cp" [d;src;W 15] m1)
    as [[copies m2]|err] eqn:Run2; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "caps_wr"
    [d;hd (W 0) fields;hd (W 0) (tl fields);hd (W 0) (tl (tl fields))] m2)
    as [[writes m3]|err] eqn:Run3; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (AguaLEnvPromoteFlow.part old k "caps_parts" _ (State (heap s) (localsInit [])) _ _
    eq_refl K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  assert (Width : Room old d (U (W 15))) by (rewrite u15; exact Space).
  pose proof (AguaLEnvPromoteStores.copy old k _ _ _ (State m1 (localsInit [])) _ _
    K1 Width (from_run _ _ _ _ _ _ Run2)) as K2.
  pose proof (caps_wr old k _ _ _ _ (State m2 (localsInit [])) _ _
    K2 Space (from_run _ _ _ _ _ _ Run3)) as K3.
  exact K3.
Qed.

Lemma promote_proj_table old fuel f p s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_proj_table" [f;p] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K0 Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ promote_proj_table_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1352 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [W 13] (heap s))
    as [[base m1]|err] eqn:Run1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "proj_a" [f;p] m1)
    as [[lefts m2]|err] eqn:Run2; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "proj_b" [f;p] m2)
    as [[rights m3]|err] eqn:Run3; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_cp" [hd (W 0) base;p;W 13] m3)
    as [[copies m4]|err] eqn:Run4; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "proj_wr"
    [hd (W 0) base;hd (W 0) lefts;hd (W 0) (tl lefts);
     hd (W 0) rights;hd (W 0) (tl rights);hd (W 0) (tl (tl rights));hd (W 0) (tl (tl (tl rights)))] m4)
    as [[writes m5]|err] eqn:Run5; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  destruct (alloc old k _ (State (heap s) (localsInit [])) _ _
    K0 (from_run _ _ _ _ _ _ Run1)) as [K1 Space].
  rewrite u13 in Space.
  pose proof (AguaLEnvPromoteFlow.part old k "proj_a" _ (State m1 (localsInit [])) _ _
    eq_refl K1 (from_run _ _ _ _ _ _ Run2)) as K2.
  pose proof (AguaLEnvPromoteFlow.part old k "proj_b" _ (State m2 (localsInit [])) _ _
    eq_refl K2 (from_run _ _ _ _ _ _ Run3)) as K3.
  assert (Width : Room old (hd (W 0) base) (U (W 13))) by (rewrite u13; exact Space).
  pose proof (AguaLEnvPromoteStores.copy old k _ _ _ (State m3 (localsInit [])) _ _
    K3 Width (from_run _ _ _ _ _ _ Run4)) as K4.
  pose proof (proj_wr old k _ _ _ _ _ _ _ (State m4 (localsInit [])) _ _
    K4 Space (from_run _ _ _ _ _ _ Run5)) as K5.
  exact K5.
Qed.

Lemma pci_plain old fuel f p s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "pci_plain" [f;p] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K0 Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pci_plain_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1242 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] (heap s))
    as [[cv m1]|err] eqn:Run1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 5;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m1)
    as [[base m2]|err] eqn:Run2; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (cv_keep old k _ _ (State (heap s) (localsInit [])) _ _
    K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  destruct (pci_mk old k p (W 5) _ _ _ _ (State m1 (localsInit [])) _ _
    K1 ltac:(rewrite u5; lia) (from_run _ _ _ _ _ _ Run2)) as [K2 Space].
  exact K2.
Qed.

Lemma pci_ctor old fuel f p s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "pci_ctor" [f;p] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K0 Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pci_ctor_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1238 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd2" [add p (W 5)] (heap s))
    as [[fields m1]|err] eqn:Run1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] m1)
    as [[cv m2]|err] eqn:Run2; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 7;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m2)
    as [[base m3]|err] eqn:Run3; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr2"
    [add (hd (W 0) base) (W 5);hd (W 0) fields;hd (W 0) (tl fields)] m3)
    as [[writes m4]|err] eqn:Run4; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (preserved old k "erec_rd2" _ (State (heap s) (localsInit [])) _ _
    eq_refl K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  pose proof (cv_keep old k _ _ (State m1 (localsInit [])) _ _
    K1 (from_run _ _ _ _ _ _ Run2)) as K2.
  destruct (pci_mk old k p (W 7) _ _ _ _ (State m2 (localsInit [])) _ _
    K2 ltac:(rewrite u7; lia) (from_run _ _ _ _ _ _ Run3)) as [K3 Space].
  rewrite u7 in Space.
  assert (Tail : Room old (add (hd (W 0) base) (W 5)) 2).
  { apply (offset old _ _ 5 2 Space); lia. }
  pose proof (erec_wr2 old k _ _ _ (State m3 (localsInit [])) _ _
    K3 Tail (from_run _ _ _ _ _ _ Run4)) as K4.
  exact K4.
Qed.

Lemma pci_defn old fuel f p s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "pci_defn" [f;p] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K0 Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pci_defn_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1239 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd3" [add p (W 5)] (heap s))
    as [[fields m1]|err] eqn:Run1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] m1)
    as [[cv m2]|err] eqn:Run2; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_e" [f;hd (W 0) fields] m2)
    as [[es m3]|err] eqn:Run3; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 8;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m3)
    as [[base m4]|err] eqn:Run4; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr3"
    [add (hd (W 0) base) (W 5);hd (W 0) es;hd (W 0) (tl fields);
     hd (W 0) (tl (tl fields))] m4)
    as [[writes m5]|err] eqn:Run5; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (preserved old k "erec_rd3" _ (State (heap s) (localsInit [])) _ _
    eq_refl K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  pose proof (cv_keep old k _ _ (State m1 (localsInit [])) _ _
    K1 (from_run _ _ _ _ _ _ Run2)) as K2.
  pose proof (preserved old k "promote_e" _ (State m2 (localsInit [])) _ _
    eq_refl K2 (from_run _ _ _ _ _ _ Run3)) as K3.
  destruct (pci_mk old k p (W 8) _ _ _ _ (State m3 (localsInit [])) _ _
    K3 ltac:(rewrite u8; lia) (from_run _ _ _ _ _ _ Run4)) as [K4 Space].
  rewrite u8 in Space.
  assert (Tail : Room old (add (hd (W 0) base) (W 5)) 3).
  { apply (offset old _ _ 5 3 Space); lia. }
  pose proof (erec_wr3 old k _ _ _ _ (State m4 (localsInit [])) _ _
    K4 Tail (from_run _ _ _ _ _ _ Run5)) as K5.
  exact K5.
Qed.

Lemma pci_ind old fuel f p s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "pci_ind" [f;p] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K0 Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pci_ind_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1240 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] (heap s))
    as [[cv m1]|err] eqn:Run1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 20;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m1)
    as [[base m2]|err] eqn:Run2; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_caps"
    [f;add p (W 5);add (hd (W 0) base) (W 5)] m2)
    as [[writes m3]|err] eqn:Run3; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (cv_keep old k _ _ (State (heap s) (localsInit [])) _ _
    K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  destruct (pci_mk old k p (W 20) _ _ _ _ (State m1 (localsInit [])) _ _
    K1 ltac:(rewrite u20; lia) (from_run _ _ _ _ _ _ Run2)) as [K2 Space].
  rewrite u20 in Space.
  assert (Tail : Room old (add (hd (W 0) base) (W 5)) 15).
  { apply (offset old _ _ 5 15 Space); lia. }
  pose proof (promote_caps old k _ _ _ (State m2 (localsInit [])) _ _
    K2 Tail (from_run _ _ _ _ _ _ Run3)) as K3.
  exact K3.
Qed.

Lemma pci_rec old fuel f p s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "pci_rec" [f;p] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K0 Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pci_rec_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1243 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd4" [add p (W 5)] (heap s))
    as [[fields m1]|err] eqn:Run1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] m1)
    as [[cv m2]|err] eqn:Run2; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 9;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m2)
    as [[base m3]|err] eqn:Run3; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rec_block"
    [add (hd (W 0) base) (W 5);hd (W 0) fields;hd (W 0) (tl fields);
     hd (W 0) (tl (tl (tl fields)))] m3)
    as [[block m4]|err] eqn:Run4; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_rules"
    [f;hd (W 0) (tl (tl fields));hd (W 0) (tl (tl (tl fields)));
     hd (W 0) block] m4)
    as [[writes m5]|err] eqn:Run5; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (preserved old k "erec_rd4" _ (State (heap s) (localsInit [])) _ _
    eq_refl K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  pose proof (cv_keep old k _ _ (State m1 (localsInit [])) _ _
    K1 (from_run _ _ _ _ _ _ Run2)) as K2.
  destruct (pci_mk old k p (W 9) _ _ _ _ (State m2 (localsInit [])) _ _
    K2 ltac:(rewrite u9; lia) (from_run _ _ _ _ _ _ Run3)) as [K3 Space].
  rewrite u9 in Space.
  assert (Tail : Room old (add (hd (W 0) base) (W 5)) 4).
  { apply (offset old _ _ 5 4 Space); lia. }
  destruct (AguaLEnvPromoteRules.rec_block old k _ _ _ _ (State m3 (localsInit [])) _ _
    K3 Tail (from_run _ _ _ _ _ _ Run4)) as [K4 Rules].
  pose proof (AguaLEnvPromoteRules.rules old k _ _ _ _ (State m4 (localsInit [])) _ _
    K4 Rules (from_run _ _ _ _ _ _ Run5)) as K5.
  exact K5.
Qed.

End AguaLEnvPromoteRecords.
