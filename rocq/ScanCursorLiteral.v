(** Direct indexed literal matching from the pinned fast scanner, with
    exact success/failure agreement and suffix positions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorLiteral.
Fixpoint matchFuel(fuel:nat)(b:Bytes)(i:nat)(lit:Bytes)(k:nat):bool:=
  match fuel with
  |0=>true
  |S fuel=>if k<?length lit then if i<?length b then
      Nat.eqb(ScanCursor.byteAt b i)(ScanCursor.byteAt lit k)&&matchFuel fuel b(S i)lit(S k)
    else false else true
  end.
Definition matchLit(b:Bytes)(i:nat)(lit:Bytes)(k:nat):bool:=matchFuel(length lit-k)b i lit k.
Lemma matchFuel_list:forall fuel b i lit k,length lit-k<=fuel->matchFuel fuel b i lit k=
  match Scan.stripBytes(skipn k lit)(skipn i b)with Some _=>true|None=>false end.
Proof.
  induction fuel as[|fuel ih];intros b i lit k enough.
  - cbn[matchFuel];rewrite ScanCursor.suffix_end by lia;reflexivity.
  - cbn[matchFuel];destruct(k<?length lit)eqn:kl.
    + apply Nat.ltb_lt in kl;rewrite(ScanCursor.suffix_cons lit k kl).
      destruct(i<?length b)eqn:ib.
      * apply Nat.ltb_lt in ib;rewrite(ScanCursor.suffix_cons b i ib).
        cbn[Scan.stripBytes];rewrite Nat.eqb_sym.
        destruct(Nat.eqb(ScanCursor.byteAt lit k)(ScanCursor.byteAt b i));cbn[andb];[apply ih;lia|reflexivity].
      * apply Nat.ltb_ge in ib;rewrite(ScanCursor.suffix_end b i ib);reflexivity.
    + apply Nat.ltb_ge in kl;rewrite(ScanCursor.suffix_end lit k kl);reflexivity.
Qed.
Theorem matchLit_list:forall b i lit k,matchLit b i lit k=
  match Scan.stripBytes(skipn k lit)(skipn i b)with Some _=>true|None=>false end.
Proof. intros;apply matchFuel_list;lia. Qed.
Lemma strip_suffix:forall prefix input rest,Scan.stripBytes prefix input=Some rest->rest=skipn(length prefix)input.
Proof.
  induction prefix as[|x prefix ih];intros input rest run.
  - inversion run;reflexivity.
  - destruct input as[|y input];[discriminate|];cbn[Scan.stripBytes]in run.
    destruct(Nat.eqb x y);[exact(ih input rest run)|discriminate].
Qed.
Theorem matchLit_success:forall b i lit k,matchLit b i lit k=true<->
  Scan.stripBytes(skipn k lit)(skipn i b)=Some(skipn(i+(length lit-k))b).
Proof.
  intros b i lit k;rewrite matchLit_list.
  destruct(Scan.stripBytes(skipn k lit)(skipn i b))as[rest|]eqn:run.
  - pose proof(strip_suffix _ _ _ run)as suffix.
    rewrite length_skipn,skipn_skipn in suffix.
    replace(length lit-k+i)with(i+(length lit-k))in suffix by lia.
    subst rest;split;intro;reflexivity.
  - split;discriminate.
Qed.
Theorem matchLit_failure:forall b i lit k,matchLit b i lit k=false<->
  Scan.stripBytes(skipn k lit)(skipn i b)=None.
Proof. intros;rewrite matchLit_list;destruct(Scan.stripBytes _ _);split;congruence. Qed.
Theorem cursor_step_no_wrap:forall width (b:Bytes) i,length b<width->i<length b->(i+1)mod width=i+1.
Proof. intros;apply Nat.mod_small;lia. Qed.
Theorem skip_no_wrap:forall width p b i,length b<width->i<=length b->ScanCursor.skip p b i<width.
Proof.
  intros width p b i size bound;pose proof(proj2(ScanCursor.skip_bounds p b i))as hi.
  rewrite Nat.max_r in hi by lia;lia.
Qed.
End ScanCursorLiteral.
Print Assumptions ScanCursorLiteral.matchLit_success.
Print Assumptions ScanCursorLiteral.matchLit_failure.
Print Assumptions ScanCursorLiteral.cursor_step_no_wrap.
