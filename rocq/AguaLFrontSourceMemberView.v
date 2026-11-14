(** Typed view of the actual five-word next_member result.  The remaining
    fuel records exactly the whitespace/comma prefix consumed before a field
    or closing brace; it will be shared with the source object loop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorKey ScanCursorValue ScanFastKey
 AguaLFrontKeyOracle AguaLFrontSourceMemberModel.
Import ListNotations ScanTypes AguaLFrontKeyOracle AguaLFrontSourceMemberModel.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberView.
Definition wantCode (want:bool) : nat := if want then 1 else 0.
Inductive MemberView :=
 | MemberBad
 | MemberClose (position:nat)(want:bool)
 | MemberField (position:nat)(key:Key)(value:nat).
Definition viewWords view := match view with
 | MemberBad=>sourceMemberError
 | MemberClose position want=>[1;position;wantCode want;0;0]
 | MemberField position key value=>[2;position;1;keyCode key;value]end.
Definition quoteView b i want :=
 if negb want then MemberBad else
 let ending:=ScanCursorKey.keyEnd b(i+1)in
 if ending=?0 then MemberBad else
 let value:=ScanCursorValue.valueAt b i ending in
 if value=?i then MemberBad else
 MemberField i(ScanFastKey.keyAt b i(ending-(i+1)))value.
Inductive MemberViewStep := ViewDone:MemberView->MemberViewStep | ViewMore:nat->bool->MemberViewStep.
Definition viewNext b i want :=
 if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then ViewMore(S i)want else
 if c=?125 then ViewDone(MemberClose i want)else
 if c=?44 then if want then ViewDone MemberBad else ViewMore(S i)true else
 if c=?34 then ViewDone(quoteView b i want)else ViewDone MemberBad
 else ViewDone MemberBad.
Fixpoint viewFuel fuel b i want : option(MemberView*nat) := match fuel with
 |0=>None
 |S fuel=>match viewNext b i want with
  |ViewDone view=>Some(view,fuel)
  |ViewMore next want'=>viewFuel fuel b next want' end end.
Definition encodeViewStep step := match step with
 |ViewDone view=>SourceDone(viewWords view)
 |ViewMore i want=>SourceMore i(wantCode want)end.
Lemma quote_view_source b i want : sourceMemberQuote b i(wantCode want)=viewWords(quoteView b i want).
Proof.
 destruct want;unfold wantCode,sourceMemberQuote,quoteView;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0),
 (ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);reflexivity.
Qed.
Lemma next_view_source b i want : sourceMemberNext b i(wantCode want)=encodeViewStep(viewNext b i want).
Proof.
 unfold sourceMemberNext,viewNext.
 destruct(i<?length b), (Scan.isWs(ScanCursor.byteAt b i)),
 (ScanCursor.byteAt b i=?125),(ScanCursor.byteAt b i=?44),(ScanCursor.byteAt b i=?34);
 cbn[encodeViewStep];try reflexivity;try rewrite quote_view_source;try reflexivity;
 destruct want;reflexivity.
Qed.
Theorem fuel_view_source fuel b i want : sourceMemberFuel fuel b i(wantCode want)=
 option_map(fun result=>viewWords(fst result))(viewFuel fuel b i want).
Proof.
 revert i want;induction fuel as[|fuel IH];intros i want;[reflexivity|].
 cbn[sourceMemberFuel viewFuel];rewrite next_view_source.
 destruct(viewNext b i want);cbn[encodeViewStep];[reflexivity|apply IH].
Qed.
End AguaLFrontSourceMemberView.
Print Assumptions AguaLFrontSourceMemberView.fuel_view_source.
