(** Generated recursor pins and minor-layout diagnostics. The constructor
    name is retained through the field classification walk for exact errors. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceDiagnosticResult SourceDiagnosticBlockData DisplayName ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceDiagnosticBlockData.
Unset Implicit Arguments.
Module SourceDiagnosticRecData.
Module R:=SourceDiagnosticResult.
Module D:=SourceDiagnosticBlockData.
Module K:=GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition guard:=R.guard.
Definition ret{A}(a:A):=R.ret a.
Definition fail{A}kind site msg:R.Result A:=R.fail kind site msg.
Local Open Scope diagnostic_data_scope.
Definition targetRecPins p block : R.Result unit :=
  guard (B.blockRecLpsOk p) Invalid UndeclaredLevel(text("target rec: the recursor's level parameters are not the generated ones"%string)) ;;
  guard (B.blockRecNamesUnreserved p) Invalid ReservedName(text("target rec: a recursor is named for a pinned basis constant, a literal guard's slot or a certified Nat operation"%string)) ;;
  let own := filter (fun rc => B.rs_tgt rc <? B.blockK p) (B.bs_recs p) in
  let aux := filter (fun rc => negb (B.rs_tgt rc <? B.blockK p)) (B.bs_recs p) in
  guard (B.blockRecNameSetOk (withRecs p own)) Invalid ParameterMismatch(text("target rec: the block's recursor names are not the generated ones (one T.rec per member)"%string)) ;;
  let want := map (auxRecName (hd NAnon (B.memberNames p))) (seq 0 (List.length aux)) in
  let got := map (fun rc => cv_name (B.rs_cvR rc)) aux in
  guard ((List.length got =? List.length want) && forallb (fun n => Name_mem n got) want && forallb (fun n => Name_mem n want) got) Invalid ParameterMismatch(text("target rec: the block's auxiliary recursor names are not the generated ones (T.rec_1 "%string)++[8230]++text(" T.rec_n)"%string)) ;;
  guard (Name_nodup (map (fun rc => cv_name (B.rs_cvR rc)) (B.bs_recs p))) Invalid DuplicateName(text("target rec: two recursors of the block share a name"%string)) ;;
  match B.blockSplit block with Some (cvs,(cs,rs)) =>
    guard ((List.length cvs =? B.blockK p) && (List.length rs =? List.length (B.bs_recs p)) &&
      list_Name_eqb (map (fun c => cv_name (fst c)) (B.allCtors p)) (map (fun c => cv_name (fst c)) cs)) Invalid CtorReturn(text("target rec: the recursor record is not the generated recursor (constructor grouping)"%string))
  | None => fail Invalid CtorTelescope(text("target rec: the block does not split"%string)) end.
Definition classMinorSlot rd c ctor : R.Result (nat * list (nat*nat)) :=
  match filterMap (fun s => match nth_error (readSlots rd) s with Some (Minor c' ctor' ihs) =>
    if (c' =? c) && Name_eqb ctor' ctor then Some (s,ihs) else None | _ => None end) (seq 0 (List.length (readSlots rd))) with
  | [x] => ret x | _ => fail Invalid ParameterMismatch(text("generated recursor: the recursors' prefix does not have exactly one minor premise for "%string)++DisplayName.render ctor++text(" (official: invalid recursor)"%string)) end.
Fixpoint classFieldsOf p ctor ihs i fs : R.Result (list ClassField) :=
  match fs with [] => ret [] | f::fs =>
    let w := fvarTypeD f in
    k <- (match nestOcc (B.memberNames p) 0 0 w,filter (fun q => fst q =? i) ihs with
      | false,[] => ret FieldOrdinary
      | true,[(_,t)] => ret (FieldRecursive t (List.length (fst (B.piBinders w))))
      | _,_ => fail Invalid NonValidOccurrence(text("generated recursor: the inductive hypotheses of "%string)++DisplayName.render ctor++text("'s minor premise are not its recursive fields (official: invalid recursor)"%string)) end) ;;
    ks <- classFieldsOf p ctor ihs (S i) fs ;; ret (k::ks) end.
Definition classKeyOf np params k : R.Result ClassKey :=
  let k := classKeyCanon params k in
  guard (forallb (fun x => (bvarBound x =? 0) && (fvarRange x <=? np)) (classArgs k)) Invalid ContainerLocalVariable(text("target rec: the major's parameters mention more than the recursor's parameters"%string)) ;; ret k.

Theorem pins_erasure p block:R.erase(targetRecPins p block)=K.targetRecPins p block.
Proof.
 unfold targetRecPins,K.targetRecPins.
 do 5(apply D.bind_erasure;[apply R.erase_guard|intro]).
 destruct(B.blockSplit block)as[[cvs[cs rs]]|];[apply R.erase_guard|reflexivity].
Qed.
Theorem minor_erasure rd c ctor:R.erase(classMinorSlot rd c ctor)=K.classMinorSlot rd c ctor.
Proof.
 unfold classMinorSlot,K.classMinorSlot.
 destruct(filterMap _ _)as[|a[|b rest]];reflexivity.
Qed.
Theorem fields_erasure p ctor ihs fs:forall i,R.erase(classFieldsOf p ctor ihs i fs)=K.classFieldsOf p ihs i fs.
Proof.
 induction fs;intro i;[reflexivity|].
 cbn[classFieldsOf K.classFieldsOf];apply D.bind_erasure.
 - destruct(nestOcc _ _ _ _), (filter _ ihs)as[|[ix cl][|y rest]];reflexivity.
 - intro k;apply D.bind_erasure;[apply IHfs|intro;reflexivity].
Qed.
Theorem key_erasure np params k:R.erase(classKeyOf np params k)=K.classKeyOf np params k.
Proof. unfold classKeyOf,K.classKeyOf;apply D.bind_erasure;[apply R.erase_guard|intro;reflexivity]. Qed.
End SourceDiagnosticRecData.
Print Assumptions SourceDiagnosticRecData.pins_erasure.
Print Assumptions SourceDiagnosticRecData.fields_erasure.
