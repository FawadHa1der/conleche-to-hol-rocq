(** Exact source display escaping over Unicode codepoints. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanDecimalRender DisplayAccumulator.
Import ListNotations DisplayAccumulator.
Open Scope nat_scope.
Unset Implicit Arguments.
Module DisplayEscape.
Definition unsafeChar c := let v:=Z.of_nat c in ((v <? 32) || ((127 <=? v) && (v <=? 160)) || (v =? 173) ||
  ((1536 <=? v) && (v <=? 1541)) || (v =? 1564) || (v =? 1757) || (v =? 1807) ||
  ((2192 <=? v) && (v <=? 2193)) || (v =? 2274) || (v =? 5760) || (v =? 6158) ||
  ((8192 <=? v) && (v <=? 8207)) || ((8232 <=? v) && (v <=? 8239)) ||
  ((8287 <=? v) && (v <=? 8292)) || ((8294 <=? v) && (v <=? 8303)) || (v =? 12288) ||
  (v =? 65279) || ((65529 <=? v) && (v <=? 65531)) ||
  (v =? 69821) || (v =? 69837) || ((78896 <=? v) && (v <=? 78911)) ||
  ((113824 <=? v) && (v <=? 113827)) || ((119155 <=? v) && (v <=? 119162)) ||
  (v =? 917505) || ((917536 <=? v) && (v <=? 917631)))%Z.
Definition upper c:=if (97<=?c)&&(c<=?122)then c-32 else c.
(** Char.toUpper uses wrapped UInt32 subtraction/addition. This is its
    source value operation, before erasing the scalar-validity proof. *)
Definition sourceUpper c:=if (97<=?c)&&(c<=?122)then
  Z.to_nat((Z.of_nat c+(65-97)mod 4294967296)mod 4294967296)%Z else c.
Theorem upper_refines c:sourceUpper c=upper c.
Proof.
  unfold sourceUpper,upper;destruct((97<=?c)&&(c<=?122))eqn:E;[|reflexivity].
  apply andb_true_iff in E as[A B];apply Nat.leb_le in A;apply Nat.leb_le in B.
  change(Z.to_nat((Z.of_nat c+4294967264)mod 4294967296)=c-32).
  replace(Z.of_nat c+4294967264)%Z with((Z.of_nat c-32)+1*4294967296)%Z by lia.
  rewrite Z.mod_add by lia;rewrite Z.mod_small by lia.
  apply Nat2Z.inj;rewrite Z2Nat.id by lia;rewrite Nat2Z.inj_sub by lia;cbn;lia.
Qed.
Definition codeEscape c:=
  let ds:=map upper(ScanDecimalRender.toDigitsCore 16(S c)c[])in
  [92;117;123]++repeat 48(4-length ds)++ds++[125].
Definition escapeOne close c:=
  if c=?92 then [92;92]else
  if (c=?close)||unsafeChar c then codeEscape c else[c].
Definition escaped a close s:=fold_left(fun a c=>piece a(escapeOne close c)1)s a.
Definition str s:=finish(piece(escaped(piece empty[34]0)34 s)[34]0).
Definition hexDigit c:=(48<=c<=57)\/(65<=c<=70).
Lemma upper_digit n:n<16->hexDigit(upper(ScanDecimalRender.digitChar n)).
Proof.
  do 16(destruct n as[|n];[vm_compute;lia|]);lia.
Qed.
Lemma core_hex fuel n ds:Forall hexDigit(map upper ds)->
  Forall hexDigit(map upper(ScanDecimalRender.toDigitsCore 16 fuel n ds)).
Proof.
  revert n ds;induction fuel as[|fuel IH];intros n ds H;cbn[ScanDecimalRender.toDigitsCore];[assumption|].
  pose proof(Nat.mod_upper_bound n 16 ltac:(lia))as M.
  destruct(n/16=?0);[cbn[map];constructor;[apply upper_digit;lia|assumption]|].
  apply IH;cbn[map];constructor;[apply upper_digit;lia|assumption].
Qed.
Lemma padding_ascii n:Forall(fun x=>x<128)(repeat 48 n).
Proof. induction n;constructor;auto;lia. Qed.
Theorem codeEscape_ascii c:Forall(fun x=>x<128)(codeEscape c).
Proof.
  unfold codeEscape;repeat rewrite Forall_app.
  split;[repeat(apply Forall_cons;[lia|]);apply Forall_nil|].
  split;[apply padding_ascii|].
  split.
  - eapply Forall_impl with(P:=hexDigit);[unfold hexDigit;intros;lia|].
    apply core_hex;constructor.
  - constructor;[lia|constructor].
Qed.
Theorem codeEscape_width c:8<=length(codeEscape c).
Proof.
  unfold codeEscape;rewrite !length_app,repeat_length;cbn[length];lia.
Qed.
Theorem escaped_valid s a close:Valid a->Valid(escaped a close s).
Proof.
  revert a;induction s as[|c s IH];intros a V;cbn[escaped fold_left];[assumption|].
  apply IH;apply piece_valid;assumption.
Qed.
Theorem escaped_full s a close:full a=true->
  escaped a close s=mkAcc(out a)(len a)(dropped a+length s)true.
Proof.
  revert a;induction s as[|c s IH];intros a H.
  - destruct a;cbn in *;subst;unfold escaped;cbn;rewrite Nat.add_0_r;reflexivity.
  - change(escaped(piece a(escapeOne close c)1)close s=
      mkAcc(out a)(len a)(dropped a+length(c::s))true).
    rewrite piece_full by assumption;rewrite IH by reflexivity;cbn;f_equal;lia.
Qed.
End DisplayEscape.
Print Assumptions DisplayEscape.codeEscape_ascii.
Print Assumptions DisplayEscape.escaped_valid.
Print Assumptions DisplayEscape.escaped_full.
Print Assumptions DisplayEscape.upper_refines.
