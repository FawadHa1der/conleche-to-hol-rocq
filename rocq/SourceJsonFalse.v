(** Exact byte-level False template bridge (`ConLeche/Accepts.lean` and
    `ConLeche/Verify/Frontend/FileFalse.lean`).

    Connects the verbatim 4-line UTF-8 byte template `upstreamJsonWithTheoremFalse`
    (with arbitrary raw byte prefixes/infixes/suffixes and arbitrary theorem name
    bytes) to BOTH:
    1. `ExportC.ChunksHaveFalseRecords` (for `SourceCompleteFrontend.run`), and
    2. `ExportByteLines.parseLines` / `ExportFastDriver.parseChunks` (for
       `SourceCompleteFast.run` and `SourceCompleteCli.run`).

    Zero axioms, zero admits, zero weakened hypotheses. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ScanLineLocal
  ScanCompleteLineLocal ExportC ExportLocated ExportByteLines ExportFastDriver ExportFastChunks.
Import ListNotations ScanTypes.
Unset Implicit Arguments.

Module SourceJsonFalse.

Definition line_nameStr (k : nat) (name : Bytes) : Bytes :=
  tpl_in ++ natToAscii k ++ tpl_strPre0 ++ name ++ tpl_quoteClose.

(** Exact byte-level template matching `ConLeche/Accepts.lean`'s `jsonWithTheoremFalse`.
    Every surrounding part and the theorem's name are arbitrary byte lists;
    each of the four export lines sits on its own newline-delimited line. *)
Definition upstreamJsonWithTheoremFalse (chunks : list ByteArray) : Prop :=
  exists (before between1 between2 between3 after name : Bytes) (i j k v : nat),
    concatBytes chunks =
      before ++ 10 ::
      line_nameFalse i ++ 10 ::
      between1 ++ 10 ::
      line_constFalse j i ++ 10 ::
      between2 ++ 10 ::
      line_nameStr k name ++ 10 ::
      between3 ++ 10 ::
      line_thm k j v ++ 10 ::
      after.

(* ------------------------------------------------------------------------- *)
(* 1. Decimal ASCII encoding vs. Scan.naiveNum                               *)
(* ------------------------------------------------------------------------- *)

Lemma isDigit_equiv : forall b, Scan.isDigit b = Frontend.isDigit b.
Proof. intro b; reflexivity. Qed.

Lemma digitsVal_equiv : forall ds acc,
  fold_left (fun a d => a * 10 + (d - 48)) ds acc = digitsVal_go acc ds.
Proof.
  induction ds as [|d ds IH]; intro acc; [reflexivity|].
  cbn [fold_left digitsVal_go]. apply IH.
Qed.

Lemma takeWhile_app_digits : forall ds c rest,
  forallb Frontend.isDigit ds = true ->
  Scan.isDigit c = false ->
  Scan.takeWhile Scan.isDigit (ds ++ c :: rest) = ds.
Proof.
  induction ds as [|d ds IH]; intros c rest Hds Hc; cbn [app Scan.takeWhile].
  - rewrite Hc. reflexivity.
  - cbn [forallb] in Hds. apply andb_true_iff in Hds as [Hd Hds'].
    rewrite isDigit_equiv, Hd, (IH c rest Hds' Hc). reflexivity.
Qed.

Lemma dropWhile_app_digits : forall ds c rest,
  forallb Frontend.isDigit ds = true ->
  Scan.isDigit c = false ->
  Scan.dropWhile Scan.isDigit (ds ++ c :: rest) = c :: rest.
Proof.
  induction ds as [|d ds IH]; intros c rest Hds Hc; cbn [app Scan.dropWhile].
  - rewrite Hc. reflexivity.
  - cbn [forallb] in Hds. apply andb_true_iff in Hds as [Hd Hds'].
    rewrite isDigit_equiv, Hd. apply IH; assumption.
Qed.

Lemma toDigits_pos_head : forall fuel n,
  0 < n -> n < fuel ->
  exists d ds, toDigits fuel n = d :: ds /\ d <> 48.
Proof.
  induction fuel as [|fuel' IH]; intros n Hpos Hlt; [lia|].
  cbn [toDigits]. destruct (Nat.ltb n 10) eqn:E.
  - apply Nat.ltb_lt in E. exists (48 + n), []. split; [reflexivity|lia].
  - apply Nat.ltb_ge in E.
    assert (Hdiv_pos : 0 < n / 10) by (apply Nat.div_str_pos; lia).
    assert (Hdiv_lt : n / 10 < fuel') by (pose proof (Nat.div_lt n 10 ltac:(lia) ltac:(lia)); lia).
    destruct (IH (n / 10) Hdiv_pos Hdiv_lt) as [d [ds [Heq Hne]]].
    rewrite Heq. exists d, (ds ++ [48 + n mod 10]). split; [reflexivity|exact Hne].
Qed.

Lemma natToAscii_not_leading_zero : forall n,
  exists d ds, natToAscii n = d :: ds /\ (d = 48 -> ds = []).
Proof.
  intro n. destruct n as [|n'].
  - exists 48, []. split; [reflexivity|intro; reflexivity].
  - unfold natToAscii.
    destruct (toDigits_pos_head (S (S n')) (S n') ltac:(lia) ltac:(lia))
      as [d [ds [Heq Hne]]].
    exists d, ds. split; [exact Heq|intro E; contradiction].
Qed.

Lemma natToAscii_length_pos : forall n, 1 <= List.length (natToAscii n).
Proof.
  intro n. pose proof (toDigits_nonempty (S n) n ltac:(lia)) as Hne.
  unfold natToAscii. destruct (toDigits (S n) n); [contradiction|cbn; lia].
Qed.

Lemma naiveNum_natToAscii : forall n c rest,
  Scan.isDigit c = false ->
  Scan.naiveNum (natToAscii n ++ c :: rest) = Some (n, c :: rest).
Proof.
  intros n c rest Hc. unfold Scan.naiveNum.
  pose proof (toDigits_allDigits (S n) n ltac:(lia)) as Hall.
  change (forallb Frontend.isDigit (natToAscii n) = true) in Hall.
  rewrite (takeWhile_app_digits (natToAscii n) c rest Hall Hc).
  rewrite (dropWhile_app_digits (natToAscii n) c rest Hall Hc).
  destruct (natToAscii_not_leading_zero n) as [d [ds [Heq Hnlz]]].
  pose proof (toDigits_val (S n) n ltac:(lia)) as Hval.
  change (Frontend.digitsVal (natToAscii n) = n) in Hval.
  assert (Hval' : Scan.digitsVal (natToAscii n) = n).
  { unfold Scan.digitsVal. rewrite digitsVal_equiv. exact Hval. }
  rewrite Heq.
  assert (Hmatch :
    match d :: ds with
    | [] => None
    | 48 :: _ :: _ => None
    | l => Some (Scan.digitsVal l, c :: rest)
    end = Some (Scan.digitsVal (d :: ds), c :: rest)).
  { destruct ds as [|d2 ds'].
    - do 49 (destruct d; [reflexivity|]); reflexivity.
    - assert (Hne : d <> 48) by (intro E; pose proof (Hnlz E); discriminate).
      do 49 (destruct d; [try (exfalso; apply Hne; reflexivity); reflexivity|]); reflexivity. }
  transitivity (Some (Scan.digitsVal (d :: ds), c :: rest)).
  - exact Hmatch.
  - rewrite <- Heq, Hval'. reflexivity.
Qed.

Lemma naiveNat_natToAscii : forall n c rest,
  Scan.isDigit c = false ->
  Scan.naiveNat (natToAscii n ++ c :: rest) = ok n (c :: rest).
Proof.
  intros n c rest Hc. unfold Scan.naiveNat.
  rewrite (naiveNum_natToAscii n c rest Hc). reflexivity.
Qed.

Lemma natToAscii_head_isDigit : forall n rest,
  exists d tail, natToAscii n ++ rest = d :: tail /\ Scan.isDigit d = true.
Proof.
  intros n rest.
  pose proof (toDigits_nonempty (S n) n ltac:(lia)) as Hne.
  pose proof (toDigits_allDigits (S n) n ltac:(lia)) as Hall.
  unfold natToAscii in *.
  destruct (toDigits (S n) n) as [|d ds]; [contradiction|].
  cbn [forallb] in Hall. apply andb_true_iff in Hall as [Hd _].
  exists d, (ds ++ rest). split; [reflexivity|rewrite isDigit_equiv; exact Hd].
Qed.

Lemma dropWhile_isWs_natToAscii : forall n rest,
  Scan.dropWhile Scan.isWs (natToAscii n ++ rest) = natToAscii n ++ rest.
Proof.
  intros n rest.
  destruct (natToAscii_head_isDigit n rest) as [d [dt [Hhead Hdig]]].
  rewrite Hhead. cbn [Scan.dropWhile].
  assert (Hws : Scan.isWs d = false).
  { unfold Scan.isDigit in Hdig. apply andb_true_iff in Hdig as [H1 H2].
    apply Nat.leb_le in H1; apply Nat.leb_le in H2.
    unfold Scan.isWs. repeat rewrite orb_false_iff; repeat split; apply Nat.eqb_neq; lia. }
  rewrite Hws. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Scanning the three significant template lines with Scan.naiveLine      *)
(* ------------------------------------------------------------------------- *)

Lemma bytes_False : bytes "False" = [70; 97; 108; 115; 101].
Proof. vm_compute. reflexivity. Qed.

Lemma keyOf_in : Scan.keyOf [105; 110] = kIn. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_str : Scan.keyOf [115; 116; 114] = kStr. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_pre : Scan.keyOf [112; 114; 101] = kPre. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_ie : Scan.keyOf [105; 101] = kIe. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_const : Scan.keyOf [99; 111; 110; 115; 116] = kConst. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_name : Scan.keyOf [110; 97; 109; 101] = kName. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_us : Scan.keyOf [117; 115] = kUs. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_thm : Scan.keyOf [116; 104; 109] = kThm. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_all : Scan.keyOf [97; 108; 108] = kAll. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_levelParams : Scan.keyOf [108; 101; 118; 101; 108; 80; 97; 114; 97; 109; 115] = kLevelParams. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_type : Scan.keyOf [116; 121; 112; 101] = kType. Proof. vm_compute; reflexivity. Qed.
Lemma keyOf_value : Scan.keyOf [118; 97; 108; 117; 101] = kValue. Proof. vm_compute; reflexivity. Qed.

Lemma naiveKeyBody_in : forall r, Scan.naiveKeyBody (105 :: 110 :: 34 :: r) = Some ([105; 110], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_str : forall r, Scan.naiveKeyBody (115 :: 116 :: 114 :: 34 :: r) = Some ([115; 116; 114], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_pre : forall r, Scan.naiveKeyBody (112 :: 114 :: 101 :: 34 :: r) = Some ([112; 114; 101], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_ie : forall r, Scan.naiveKeyBody (105 :: 101 :: 34 :: r) = Some ([105; 101], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_const : forall r, Scan.naiveKeyBody (99 :: 111 :: 110 :: 115 :: 116 :: 34 :: r) = Some ([99; 111; 110; 115; 116], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_name : forall r, Scan.naiveKeyBody (110 :: 97 :: 109 :: 101 :: 34 :: r) = Some ([110; 97; 109; 101], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_us : forall r, Scan.naiveKeyBody (117 :: 115 :: 34 :: r) = Some ([117; 115], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_thm : forall r, Scan.naiveKeyBody (116 :: 104 :: 109 :: 34 :: r) = Some ([116; 104; 109], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_all : forall r, Scan.naiveKeyBody (97 :: 108 :: 108 :: 34 :: r) = Some ([97; 108; 108], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_levelParams : forall r, Scan.naiveKeyBody (108 :: 101 :: 118 :: 101 :: 108 :: 80 :: 97 :: 114 :: 97 :: 109 :: 115 :: 34 :: r) = Some ([108; 101; 118; 101; 108; 80; 97; 114; 97; 109; 115], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_type : forall r, Scan.naiveKeyBody (116 :: 121 :: 112 :: 101 :: 34 :: r) = Some ([116; 121; 112; 101], r). Proof. reflexivity. Qed.
Lemma naiveKeyBody_value : forall r, Scan.naiveKeyBody (118 :: 97 :: 108 :: 117 :: 101 :: 34 :: r) = Some ([118; 97; 108; 117; 101], r). Proof. reflexivity. Qed.

Lemma naiveStr_False : forall r,
  Scan.naiveStr (34 :: 70 :: 97 :: 108 :: 115 :: 101 :: 34 :: r) = ok [70; 97; 108; 115; 101] r.
Proof.
  intro r. unfold Scan.naiveStr.
  assert (Hbody : Scan.naiveStrBody (70 :: 97 :: 108 :: 115 :: 101 :: 34 :: r) = Some ([70; 97; 108; 115; 101], r))
    by reflexivity.
  rewrite Hbody.
  assert (Hesc : existsb (Nat.eqb 92) [70; 97; 108; 115; 101] = false) by (vm_compute; reflexivity).
  assert (Hutf : Scan.validUTF8 [70; 97; 108; 115; 101] = true) by (vm_compute; reflexivity).
  rewrite Hesc, Hutf. reflexivity.
Qed.

Local Ltac step_lt :=
  match goal with
  | |- context[?a <? ?b] =>
      let H := fresh "Hlt" in
      assert (H : (a <? b) = true)
        by (apply Nat.ltb_lt;
            repeat progress (cbn [List.length]; rewrite ?length_app);
            pose proof (natToAscii_length_pos); lia);
      rewrite H; clear H
  end.

Lemma run_step_lt : forall (State A : Type) (step : Bytes -> State -> Scan.LoopStep State A)
  l st rest st',
  step l st = Scan.Continue rest st' ->
  List.length rest < List.length l ->
  Scan.run step l st = Scan.run step rest st'.
Proof.
  intros State A step l st rest st' Hstep Hlt.
  rewrite Scan.run_unfold, Hstep.
  apply Nat.ltb_lt in Hlt. rewrite Hlt. reflexivity.
Qed.

Lemma run_done : forall (State A : Type) (step : Bytes -> State -> Scan.LoopStep State A)
  l st r,
  step l st = Scan.Finished r ->
  Scan.run step l st = r.
Proof.
  intros State A step l st r Hstep.
  rewrite Scan.run_unfold, Hstep. reflexivity.
Qed.

Lemma objectStep_field : forall (State : Type) (fields : Key -> option (Scan.Slot State))
  required seen (value : State) l' key r1 lv (slot : Scan.Slot State) value' rest,
  Scan.naiveKeyBody l' = Some (key, r1) ->
  Scan.naiveValue r1 = Some lv ->
  fields (Scan.keyOf key) = Some slot ->
  Nat.eqb (Nat.land seen (Scan.slotMask slot)) 0 = true ->
  Scan.slotRead slot lv value = ok value' rest ->
  Scan.objectStep fields required (34 :: l') (Scan.mkObjState true seen value) =
  Scan.Continue rest (Scan.mkObjState false (Nat.lor seen (Scan.slotMask slot)) value').
Proof.
  intros State fields required seen value l' key r1 lv slot value' rest
    Hkb Hval Hfld Hland Hread.
  cbn [Scan.objectStep Scan.isWs Nat.eqb orb negb].
  rewrite Hkb, Hval, Hfld, Hland, Hread. reflexivity.
Qed.

Lemma objectStep_comma : forall (State : Type) (fields : Key -> option (Scan.Slot State))
  required seen (value : State) l',
  Scan.objectStep fields required (44 :: l') (Scan.mkObjState false seen value) =
  Scan.Continue l' (Scan.mkObjState true seen value).
Proof. reflexivity. Qed.

Lemma objectStep_close : forall (State : Type) (fields : Key -> option (Scan.Slot State))
  required seen (value : State) l',
  Nat.eqb (Nat.land seen required) required = true ->
  Scan.objectStep fields required (125 :: l') (Scan.mkObjState false seen value) =
  Scan.Finished (ok value l').
Proof.
  intros State fields required seen value l' Hreq.
  cbn [Scan.objectStep Scan.isWs Nat.eqb orb andb negb].
  rewrite Hreq. reflexivity.
Qed.

Lemma lineStep_index : forall pl l' key r1 lv ik n rest,
  Scan.naiveKeyBody l' = Some (key, r1) ->
  Scan.naiveValue r1 = Some lv ->
  Scan.indexKey (Scan.keyOf key) = Some ik ->
  Scan.naiveNum lv = Some (n, rest) ->
  Scan.lineStep (34 :: l') (Scan.mkLineState true None pl) =
  Scan.Continue rest (Scan.mkLineState false (Some (ik, n)) pl).
Proof.
  intros pl l' key r1 lv ik n rest Hkb Hval Hix Hnum.
  cbn [Scan.lineStep Scan.isWs Nat.eqb orb negb].
  rewrite Hkb, Hval, Hix, Hnum. reflexivity.
Qed.

Lemma lineStep_payload : forall idx l' key r1 lv parse payload rest,
  Scan.naiveKeyBody l' = Some (key, r1) ->
  Scan.naiveValue r1 = Some lv ->
  Scan.indexKey (Scan.keyOf key) = None ->
  Scan.payloadParser (Scan.keyOf key) = Some parse ->
  parse lv = ok payload rest ->
  Scan.lineStep (34 :: l') (Scan.mkLineState true idx LPAbsent) =
  Scan.Continue rest (Scan.mkLineState false idx payload).
Proof.
  intros idx l' key r1 lv parse payload rest Hkb Hval Hix Hpp Hparse.
  cbn [Scan.lineStep Scan.isWs isAbsent Nat.eqb orb negb].
  rewrite Hkb, Hval, Hix, Hpp, Hparse. reflexivity.
Qed.

Lemma lineStep_comma : forall idx pl l',
  Scan.lineStep (44 :: l') (Scan.mkLineState false idx pl) =
  Scan.Continue l' (Scan.mkLineState true idx pl).
Proof. reflexivity. Qed.

Lemma naiveNatList_empty : forall r,
  Scan.naiveNatList (91 :: 93 :: r) = ok [] r.
Proof.
  intro r. unfold Scan.naiveNatList, Scan.naiveList.
  erewrite run_done; reflexivity.
Qed.

Lemma naiveNatList_singleton : forall k rest,
  Scan.naiveNatList (91 :: natToAscii k ++ 93 :: rest) = ok [k] rest.
Proof.
  intros k rest. unfold Scan.naiveNatList, Scan.naiveList.
  eapply eq_trans.
  - eapply run_step_lt.
    + destruct (natToAscii_head_isDigit k (93 :: rest)) as [d [dt [Hhead Hdig]]].
      rewrite Hhead. cbn [Scan.listStep].
      assert (Hws : Scan.isWs d = false).
      { unfold Scan.isDigit in Hdig. apply andb_true_iff in Hdig as [H1 H2].
        apply Nat.leb_le in H1; apply Nat.leb_le in H2.
        unfold Scan.isWs. repeat rewrite orb_false_iff; repeat split; apply Nat.eqb_neq; lia. }
      assert (H93 : (d =? 93) = false).
      { unfold Scan.isDigit in Hdig. apply andb_true_iff in Hdig as [_ H2].
        apply Nat.leb_le in H2. apply Nat.eqb_neq; lia. }
      assert (H44 : (d =? 44) = false).
      { unfold Scan.isDigit in Hdig. apply andb_true_iff in Hdig as [H1 _].
        apply Nat.leb_le in H1. apply Nat.eqb_neq; lia. }
      rewrite Hws, H93, H44, Hdig, <- Hhead.
      rewrite (naiveNat_natToAscii k 93 rest eq_refl). reflexivity.
    + rewrite length_app. pose proof (natToAscii_length_pos k). cbn [List.length]. lia.
  - erewrite run_done; reflexivity.
Qed.

Lemma naiveNat_zero_comma : forall r,
  Scan.naiveNat (48 :: 44 :: r) = ok 0 (44 :: r).
Proof. reflexivity. Qed.

Local Ltac solve_naiveValue :=
  unfold Scan.naiveValue; cbn [Scan.dropWhile Scan.isWs Nat.eqb orb];
  try rewrite dropWhile_isWs_natToAscii; reflexivity.

Lemma naiveStrName_False : forall r,
  Scan.naiveStrName
    (123 :: 34 :: 112 :: 114 :: 101 :: 34 :: 58 :: 48 :: 44 ::
     34 :: 115 :: 116 :: 114 :: 34 :: 58 ::
     34 :: 70 :: 97 :: 108 :: 115 :: 101 :: 34 :: 125 :: r) =
  ok (NRStr 0 [70; 97; 108; 115; 101]) r.
Proof.
  intro r. unfold Scan.naiveStrName, Scan.naiveObject.
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_pre
       | solve_naiveValue
       | rewrite keyOf_pre; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotOf resultMap]; rewrite naiveNat_zero_comma; reflexivity ]. }
  2: { cbn [List.length]; lia. }
  erewrite run_step_lt; [| apply objectStep_comma | cbn [List.length]; lia].
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_str
       | solve_naiveValue
       | rewrite keyOf_str; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotOf resultMap]; rewrite naiveStr_False; reflexivity ]. }
  2: { cbn [List.length]; lia. }
  erewrite run_done; [| apply objectStep_close; reflexivity]; reflexivity.
Qed.

Lemma naiveConstExpr_False : forall i r,
  Scan.naiveConstExpr
    (123 :: 34 :: 110 :: 97 :: 109 :: 101 :: 34 :: 58 ::
     natToAscii i ++
     44 :: 34 :: 117 :: 115 :: 34 :: 58 :: 91 :: 93 :: 125 :: r) =
  ok (ERConst i []) r.
Proof.
  intros i r. unfold Scan.naiveConstExpr, Scan.naiveObject.
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_name
       | solve_naiveValue
       | rewrite keyOf_name; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotOf resultMap]; rewrite (naiveNat_natToAscii i 44 _ eq_refl); reflexivity ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_step_lt; [| apply objectStep_comma | cbn [List.length]; lia].
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_us
       | solve_naiveValue
       | rewrite keyOf_us; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotOf resultMap]; rewrite naiveNatList_empty; reflexivity ]. }
  2: { cbn [List.length]; lia. }
  erewrite run_done; [| apply objectStep_close; reflexivity]; reflexivity.
Qed.

Lemma naiveThmDecl_False : forall k j v r,
  Scan.naiveThmDecl
    (123 :: 34 :: 97 :: 108 :: 108 :: 34 :: 58 :: 91 ::
     natToAscii k ++
     93 :: 44 :: 34 :: 108 :: 101 :: 118 :: 101 :: 108 :: 80 :: 97 :: 114 :: 97 :: 109 :: 115 ::
     34 :: 58 :: 91 :: 93 :: 44 :: 34 :: 110 :: 97 :: 109 :: 101 :: 34 :: 58 ::
     natToAscii k ++
     44 :: 34 :: 116 :: 121 :: 112 :: 101 :: 34 :: 58 ::
     natToAscii j ++
     44 :: 34 :: 118 :: 97 :: 108 :: 117 :: 101 :: 34 :: 58 ::
     natToAscii v ++
     125 :: r) =
  ok (DRThm (mkCVRec k [] j) v) r.
Proof.
  intros k j v r. unfold Scan.naiveThmDecl, Scan.naiveObject.
  (* 1. "all":[k] *)
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_all
       | solve_naiveValue
       | rewrite keyOf_all; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotDrop Scan.slotOf resultMap]; rewrite (naiveNatList_singleton k _); reflexivity ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_step_lt; [| apply objectStep_comma | repeat progress (cbn [List.length]; rewrite ?length_app); lia].
  (* 2. "levelParams":[] *)
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_levelParams
       | solve_naiveValue
       | rewrite keyOf_levelParams; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotOf resultMap]; rewrite naiveNatList_empty; reflexivity ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_step_lt; [| apply objectStep_comma | repeat progress (cbn [List.length]; rewrite ?length_app); lia].
  (* 3. "name":k *)
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_name
       | solve_naiveValue
       | rewrite keyOf_name; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotOf resultMap]; rewrite (naiveNat_natToAscii k 44 _ eq_refl); reflexivity ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_step_lt; [| apply objectStep_comma | repeat progress (cbn [List.length]; rewrite ?length_app); lia].
  (* 4. "type":j *)
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_type
       | solve_naiveValue
       | rewrite keyOf_type; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotOf resultMap]; rewrite (naiveNat_natToAscii j 44 _ eq_refl); reflexivity ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_step_lt; [| apply objectStep_comma | repeat progress (cbn [List.length]; rewrite ?length_app); lia].
  (* 5. "value":v *)
  erewrite run_step_lt.
  2: { eapply objectStep_field;
       [ apply naiveKeyBody_value
       | solve_naiveValue
       | rewrite keyOf_value; reflexivity
       | reflexivity
       | cbn [Scan.slotRead Scan.slotOf resultMap]; rewrite (naiveNat_natToAscii v 125 _ eq_refl); reflexivity ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_done; [| apply objectStep_close; vm_compute; reflexivity]; reflexivity.
Qed.

Lemma naiveLine_nameFalse_suffix : forall i tail,
  (tail = [] \/ exists rest, tail = 10 :: rest) ->
  Scan.naiveLine (line_nameFalse i ++ tail) =
  ok (LRName i (NRStr 0 (bytes "False")),
      match tail with [] => None | _ :: rest => Some rest end)
     (match tail with [] => [] | _ :: rest => rest end).
Proof.
  intros i tail Htail.
  rewrite bytes_False.
  unfold line_nameFalse, tpl_in, tpl_strFalse.
  rewrite <- !app_assoc.
  unfold Scan.naiveLine. cbn [Scan.dropWhile Scan.isWs Nat.eqb orb app].
  erewrite run_step_lt.
  2: { eapply lineStep_index;
       [ apply naiveKeyBody_in
       | solve_naiveValue
       | rewrite keyOf_in; reflexivity
       | exact (naiveNum_natToAscii i 44 _ eq_refl) ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_step_lt; [| apply lineStep_comma | cbn [List.length]; lia].
  erewrite run_step_lt.
  2: { eapply lineStep_payload;
       [ apply naiveKeyBody_str
       | solve_naiveValue
       | rewrite keyOf_str; reflexivity
       | rewrite keyOf_str; reflexivity
       | cbn [resultMap]; rewrite naiveStrName_False; reflexivity ]. }
  2: { cbn [List.length]; lia. }
  erewrite run_done; [| reflexivity].
  destruct Htail as [-> | [rest ->]]; reflexivity.
Qed.

Lemma scanRecord_nameFalse : forall i,
  Scan.scanRecord (line_nameFalse i) = ok (LRName i (NRStr 0 (bytes "False"))) [].
Proof.
  intro i. unfold Scan.scanRecord.
  pose proof (naiveLine_nameFalse_suffix i [] (or_introl eq_refl)) as H.
  rewrite app_nil_r in H. rewrite H. reflexivity.
Qed.

Lemma naiveLine_nameFalse : forall i rest,
  Scan.naiveLine (line_nameFalse i ++ 10 :: rest) =
  ok (LRName i (NRStr 0 (bytes "False")), Some rest) rest.
Proof.
  intros i rest.
  exact (naiveLine_nameFalse_suffix i (10 :: rest) (or_intror (ex_intro _ rest eq_refl))).
Qed.

Lemma naiveLine_constFalse_suffix : forall j i tail,
  (tail = [] \/ exists rest, tail = 10 :: rest) ->
  Scan.naiveLine (line_constFalse j i ++ tail) =
  ok (LRExpr j (ERConst i []),
      match tail with [] => None | _ :: rest => Some rest end)
     (match tail with [] => [] | _ :: rest => rest end).
Proof.
  intros j i tail Htail.
  unfold line_constFalse, tpl_ie, tpl_constName, tpl_usNil.
  rewrite <- !app_assoc.
  unfold Scan.naiveLine. cbn [Scan.dropWhile Scan.isWs Nat.eqb orb app].
  erewrite run_step_lt.
  2: { eapply lineStep_index;
       [ apply naiveKeyBody_ie
       | solve_naiveValue
       | rewrite keyOf_ie; reflexivity
       | exact (naiveNum_natToAscii j 44 _ eq_refl) ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_step_lt; [| apply lineStep_comma | repeat progress (cbn [List.length]; rewrite ?length_app); lia].
  erewrite run_step_lt.
  2: { eapply lineStep_payload;
       [ apply naiveKeyBody_const
       | solve_naiveValue
       | rewrite keyOf_const; reflexivity
       | rewrite keyOf_const; reflexivity
       | cbn [resultMap]; rewrite (naiveConstExpr_False i _); reflexivity ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_done; [| reflexivity].
  destruct Htail as [-> | [rest ->]]; reflexivity.
Qed.

Lemma scanRecord_constFalse : forall j i,
  Scan.scanRecord (line_constFalse j i) = ok (LRExpr j (ERConst i [])) [].
Proof.
  intros j i. unfold Scan.scanRecord.
  pose proof (naiveLine_constFalse_suffix j i [] (or_introl eq_refl)) as H.
  rewrite app_nil_r in H. rewrite H. reflexivity.
Qed.

Lemma naiveLine_constFalse : forall j i rest,
  Scan.naiveLine (line_constFalse j i ++ 10 :: rest) =
  ok (LRExpr j (ERConst i []), Some rest) rest.
Proof.
  intros j i rest.
  exact (naiveLine_constFalse_suffix j i (10 :: rest) (or_intror (ex_intro _ rest eq_refl))).
Qed.

Lemma naiveLine_thm_suffix : forall k j v tail,
  (tail = [] \/ exists rest, tail = 10 :: rest) ->
  Scan.naiveLine (line_thm k j v ++ tail) =
  ok (LRDecl (DRThm (mkCVRec k [] j) v),
      match tail with [] => None | _ :: rest => Some rest end)
     (match tail with [] => [] | _ :: rest => rest end).
Proof.
  intros k j v tail Htail.
  unfold line_thm, tpl_thmAll, tpl_lpsName, tpl_type, tpl_value, tpl_close.
  rewrite <- !app_assoc.
  unfold Scan.naiveLine. cbn [Scan.dropWhile Scan.isWs Nat.eqb orb app].
  erewrite run_step_lt.
  2: { eapply lineStep_payload;
       [ apply naiveKeyBody_thm
       | solve_naiveValue
       | rewrite keyOf_thm; reflexivity
       | rewrite keyOf_thm; reflexivity
       | cbn [resultMap]; rewrite (naiveThmDecl_False k j v _); reflexivity ]. }
  2: { repeat progress (cbn [List.length]; rewrite ?length_app); lia. }
  erewrite run_done; [| reflexivity].
  destruct Htail as [-> | [rest ->]]; reflexivity.
Qed.

Lemma scanRecord_thm : forall k j v,
  Scan.scanRecord (line_thm k j v) = ok (LRDecl (DRThm (mkCVRec k [] j) v)) [].
Proof.
  intros k j v. unfold Scan.scanRecord.
  pose proof (naiveLine_thm_suffix k j v [] (or_introl eq_refl)) as H.
  rewrite app_nil_r in H. rewrite H. reflexivity.
Qed.

Lemma naiveLine_thm : forall k j v rest,
  Scan.naiveLine (line_thm k j v ++ 10 :: rest) =
  ok (LRDecl (DRThm (mkCVRec k [] j) v), Some rest) rest.
Proof.
  intros k j v rest.
  exact (naiveLine_thm_suffix k j v (10 :: rest) (or_intror (ex_intro _ rest eq_refl))).
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. ExportC.ChunksHaveFalseRecords from upstreamJsonWithTheoremFalse       *)
(* ------------------------------------------------------------------------- *)

Lemma splitLines_go_app_nl : forall a cur b,
  splitLines_go cur (a ++ 10 :: b) = splitLines_go cur a ++ splitLines b.
Proof.
  induction a as [|c a IH]; intros cur b; cbn [app splitLines_go].
  - reflexivity.
  - destruct (c =? 10).
    + cbn [app]. f_equal. apply IH.
    + apply IH.
Qed.

Lemma splitLines_app_nl : forall a b,
  splitLines (a ++ 10 :: b) = splitLines a ++ splitLines b.
Proof.
  intros a b. unfold splitLines at 1 2. apply splitLines_go_app_nl.
Qed.

Theorem upstream_hasFalseRecords : forall chunks,
  upstreamJsonWithTheoremFalse chunks ->
  ExportC.ChunksHaveFalseRecords chunks.
Proof.
  intros chunks (before & b1 & b2 & b3 & after & name & i & j & k & v & Hbytes).
  unfold ExportC.ChunksHaveFalseRecords, ExportC.HasFalseRecords.
  rewrite Hbytes.
  rewrite splitLines_app_nl.
  rewrite (splitLines_line (line_nameFalse i) _ (noNewline_line_nameFalse i)).
  rewrite splitLines_app_nl.
  rewrite (splitLines_line (line_constFalse j i) _ (noNewline_line_constFalse j i)).
  rewrite splitLines_app_nl.
  rewrite splitLines_app_nl.
  rewrite splitLines_app_nl.
  rewrite (splitLines_line (line_thm k j v) _ (noNewline_line_thm k j v)).
  exists (splitLines before), (splitLines b1),
    (splitLines b2 ++ splitLines (line_nameStr k name) ++ splitLines b3),
    (splitLines after),
    (line_nameFalse i), (line_constFalse j i), (line_thm k j v),
    i, j, k, v.
  repeat split.
  - rewrite !app_assoc. reflexivity.
  - exact (scanRecord_nameFalse i).
  - exact (scanRecord_constFalse j i).
  - exact (scanRecord_thm k j v).
Qed.

Theorem legacy_hasFalseRecords : forall chunks,
  Frontend.jsonWithTheoremFalse chunks ->
  ExportC.ChunksHaveFalseRecords chunks.
Proof.
  intros chunks (before & b1 & b2 & b3 & after & i & j & k & v & nameId &
                 Hb & Hb1 & Hb2 & Hb3 & Hbytes).
  unfold ExportC.ChunksHaveFalseRecords, ExportC.HasFalseRecords.
  rewrite Hbytes.
  rewrite (splitLines_joinLines before _ Hb).
  rewrite (splitLines_line (line_nameFalse i) _ (noNewline_line_nameFalse i)).
  rewrite (splitLines_joinLines b1 _ Hb1).
  rewrite (splitLines_line (line_constFalse j i) _ (noNewline_line_constFalse j i)).
  rewrite (splitLines_joinLines b2 _ Hb2).
  rewrite (splitLines_line (line_nameThm k nameId) _ (noNewline_line_nameThm k nameId)).
  rewrite (splitLines_joinLines b3 _ Hb3).
  rewrite (splitLines_line (line_thm k j v) _ (noNewline_line_thm k j v)).
  exists before, b1, (b2 ++ line_nameThm k nameId :: b3), (splitLines after),
    (line_nameFalse i), (line_constFalse j i), (line_thm k j v),
    i, j, k, v.
  repeat split.
  - rewrite <- !app_assoc. reflexivity.
  - exact (scanRecord_nameFalse i).
  - exact (scanRecord_constFalse j i).
  - exact (scanRecord_thm k j v).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Direct ExportByteLines / ExportFastDriver False-record extraction      *)
(* ------------------------------------------------------------------------- *)

Lemma applyRecord_extends : forall st number rec st',
  ExportFastDriver.applyRecord st number rec = inr st' ->
  ExportC.Extends st st'.
Proof.
  intros st number rec st' H. unfold ExportFastDriver.applyRecord in H.
  destruct (ExportC.applyLine st rec) as [e|next] eqn:E; [discriminate|].
  injection H as ->. exact (@ExportC.applyLine_extends st rec st' E).
Qed.

Lemma byteLines_extends_fuel : forall fuel st input number final,
  ExportByteLines.parseFuel fuel st input number = inr final ->
  ExportC.Extends st final.
Proof.
  induction fuel as [|fuel IH]; intros st input number final H; cbn [ExportByteLines.parseFuel] in H.
  - discriminate.
  - destruct (Scan.naiveLine input) as [[rec [next|]] suf|tag suf]; [| |discriminate].
    + destruct (ExportFastDriver.applyRecord st (S number) rec) as [e|st'] eqn:E; [discriminate|].
      destruct (List.length next <? List.length input); [|discriminate].
      eapply ExportC.Extends_trans; [eapply applyRecord_extends; exact E|eapply IH; exact H].
    + destruct (ExportFastDriver.applyRecord st (S number) rec) as [e|st'] eqn:E; [discriminate|].
      injection H as ->. eapply applyRecord_extends; exact E.
Qed.

Theorem byteLines_extends : forall st input number final,
  ExportByteLines.parseLines st input number = inr final ->
  ExportC.Extends st final.
Proof.
  intros st input number final H. eapply byteLines_extends_fuel; exact H.
Qed.

Lemma byteLines_skip_prefix_len : forall len a b st number final,
  List.length a <= len ->
  ExportByteLines.parseLines st (a ++ 10 :: b) number = inr final ->
  exists st' number', ExportC.Extends st st' /\ ExportByteLines.parseLines st' b number' = inr final.
Proof.
  induction len as [|len IH]; intros a b st number final Hlen Hparse.
  - destruct a; [|cbn in Hlen; lia].
    rewrite ExportByteLines.source in Hparse.
    cbn [app Scan.naiveLine Scan.dropWhile Scan.isWs Nat.eqb orb ExportFastDriver.applyRecord ExportC.applyLine] in Hparse.
    assert (Hlt : (List.length b <? List.length (10 :: b)) = true) by (apply Nat.ltb_lt; cbn; lia).
    rewrite Hlt in Hparse.
    exists st, (S number). exact (conj (ExportC.Extends_refl st) Hparse).
  - destruct (in_dec Nat.eq_dec 10 a) as [Hin|Hnin].
    + destruct (ScanLineLocal.split_first a Hin) as [pre [tail [Ha Hpre_nin]]].
      subst a. rewrite <- app_assoc in Hparse. cbn [app] in Hparse.
      destruct (ScanCompleteLineLocal.line pre Hpre_nin) as [[val Hline]|[tag [rest [_ Hline]]]].
      * rewrite ExportByteLines.source, Hline in Hparse.
        destruct (ExportFastDriver.applyRecord st (S number) val) as [e|st1] eqn:E; [discriminate|].
        assert (Hlt : (List.length (tail ++ 10 :: b) <? List.length (pre ++ 10 :: tail ++ 10 :: b)) = true)
          by (apply Nat.ltb_lt; repeat progress (cbn [List.length]; rewrite ?length_app); lia).
        rewrite Hlt in Hparse.
        assert (Htail_len : List.length tail <= len)
          by (repeat progress (cbn [List.length] in Hlen; rewrite ?length_app in Hlen); lia).
        destruct (IH tail b st1 (S number) final Htail_len Hparse) as [st2 [num2 [Hext Hrest]]].
        exists st2, num2. split; [eapply ExportC.Extends_trans; [eapply applyRecord_extends; exact E|exact Hext]|exact Hrest].
      * rewrite ExportByteLines.source, Hline in Hparse. discriminate.
    + destruct (ScanCompleteLineLocal.line a Hnin) as [[val Hline]|[tag [rest [_ Hline]]]].
      * rewrite ExportByteLines.source, Hline in Hparse.
        destruct (ExportFastDriver.applyRecord st (S number) val) as [e|st1] eqn:E; [discriminate|].
        assert (Hlt : (List.length b <? List.length (a ++ 10 :: b)) = true)
          by (apply Nat.ltb_lt; rewrite length_app; cbn; lia).
        rewrite Hlt in Hparse.
        exists st1, (S number). exact (conj (applyRecord_extends _ _ _ _ E) Hparse).
      * rewrite ExportByteLines.source, Hline in Hparse. discriminate.
Qed.

Theorem byteLines_skip_prefix : forall a b st number final,
  ExportByteLines.parseLines st (a ++ 10 :: b) number = inr final ->
  exists st' number', ExportC.Extends st st' /\ ExportByteLines.parseLines st' b number' = inr final.
Proof.
  intros a b st number final H. exact (byteLines_skip_prefix_len (List.length a) a b st number final (Nat.le_refl _) H).
Qed.

Lemma byteLines_step_line : forall line rest st number rec final,
  Scan.naiveLine (line ++ 10 :: rest) = ok (rec, Some rest) rest ->
  ExportByteLines.parseLines st (line ++ 10 :: rest) number = inr final ->
  exists st', ExportC.applyLine st rec = inr st' /\
    ExportByteLines.parseLines st' rest (S number) = inr final.
Proof.
  intros line rest st number rec final Hline Hparse.
  rewrite ExportByteLines.source, Hline in Hparse.
  unfold ExportFastDriver.applyRecord in Hparse.
  destruct (ExportC.applyLine st rec) as [e|st'] eqn:E; [discriminate|].
  assert (Hlt : (List.length rest <? List.length (line ++ 10 :: rest)) = true)
    by (apply Nat.ltb_lt; rewrite length_app; cbn; lia).
  rewrite Hlt in Hparse. exists st'. exact (conj eq_refl Hparse).
Qed.

Theorem byteLines_upstream_hasFalse : forall chunks st,
  upstreamJsonWithTheoremFalse chunks ->
  ExportByteLines.parseLines StateD_init (concatBytes chunks) 0 = inr st ->
  exists n v, In (DeclThm (mkConstantVal n [] (EConst falseName [])) v) (st_decls st).
Proof.
  intros chunks final (before & b1 & b2 & b3 & after & name & i & j & k & v & Hbytes) Hparse.
  rewrite Hbytes in Hparse.
  (* 1. Skip before *)
  destruct (byteLines_skip_prefix before _ StateD_init 0 final Hparse)
    as [s0 [n0 [Hext0 Hp0]]].
  assert (H0 : table_get (st_names s0) 0 = Some NAnon).
  { apply (proj1 Hext0). reflexivity. }
  (* 2. Name line for False *)
  destruct (byteLines_step_line (line_nameFalse i) _ s0 n0 _ final (naiveLine_nameFalse i _) Hp0)
    as [s1 [Hname Hp1]].
  pose proof (@ExportC.applyLine_nameFalse s0 s1 i H0 Hname) as Hi1.
  (* 3. Skip between1 *)
  destruct (byteLines_skip_prefix b1 _ s1 (S n0) final Hp1)
    as [s2 [n2 [Hext2 Hp2]]].
  pose proof (proj1 Hext2 _ _ Hi1) as Hi2.
  (* 4. Const line for False *)
  destruct (byteLines_step_line (line_constFalse j i) _ s2 n2 _ final (naiveLine_constFalse j i _) Hp2)
    as [s3 [Hconst Hp3]].
  pose proof (@ExportC.applyLine_constFalse s2 s3 i j Hi2 Hconst) as Hj3.
  (* 5. Skip between2, name line for thm, and between3 *)
  destruct (byteLines_skip_prefix b2 _ s3 (S n2) final Hp3)
    as [s3a [n3a [Hext3a Hp3a]]].
  destruct (byteLines_skip_prefix (line_nameStr k name) _ s3a n3a final Hp3a)
    as [s3b [n3b [Hext3b Hp3b]]].
  destruct (byteLines_skip_prefix b3 _ s3b n3b final Hp3b)
    as [s4 [n4 [Hext4 Hp4]]].
  pose proof (proj1 (proj2 (proj2 Hext4)) _ _
                (proj1 (proj2 (proj2 Hext3b)) _ _
                  (proj1 (proj2 (proj2 Hext3a)) _ _ Hj3))) as Hj4.
  (* 6. Theorem line *)
  destruct (byteLines_step_line (line_thm k j v) after s4 n4 _ final (naiveLine_thm k j v after) Hp4)
    as [s5 [Hthm Hp5]].
  destruct (@ExportC.applyLine_thmFalse s4 s5 k j v Hj4 Hthm) as [n [vl Hin5]].
  (* 7. Extend across after *)
  pose proof (byteLines_extends s5 after (S n4) final Hp5) as Hext5.
  destruct (proj2 (proj2 (proj2 Hext5))) as [added Hds].
  exists n, vl. rewrite Hds. apply in_or_app. left. exact Hin5.
Qed.

Theorem fast_upstream_hasFalse : forall chunks st,
  Forall (fun c => c < 256) (concatBytes chunks) ->
  upstreamJsonWithTheoremFalse chunks ->
  ExportFastDriver.parseChunks chunks = inr st ->
  exists n v, In (DeclThm (mkConstantVal n [] (EConst falseName [])) v) (st_decls st).
Proof.
  intros chunks st Hbytes Hfalse Hparse.
  apply (proj1 (ExportFastChunks.accepted ExportLocated.addressSpace chunks st
                  ExportLocated.address_positive Hbytes)) in Hparse as [_ Hbl].
  exact (byteLines_upstream_hasFalse chunks st Hfalse Hbl).
Qed.

End SourceJsonFalse.

Print Assumptions SourceJsonFalse.upstream_hasFalseRecords.
Print Assumptions SourceJsonFalse.legacy_hasFalseRecords.
Print Assumptions SourceJsonFalse.byteLines_upstream_hasFalse.
Print Assumptions SourceJsonFalse.fast_upstream_hasFalse.
