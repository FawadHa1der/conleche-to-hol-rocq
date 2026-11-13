(** The source streaming driver's address-space guard and located errors.
    Complete lines are reconstructed immediately; the incomplete tail is
    carried into the next chunk, and empty chunks do not terminate the fold.
    Source: Frontend/ExportC.lean chunkStep/chunkFinish/parseChunks.

    The existing list recognizer supplies each complete record. Erasure is
    proved against ExportC for every bounded input, on both outcomes. This
    does not assert the still-separate indexed scanner correspondence. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportLocated.
Inductive Failure:=Located(line:nat)(column:option nat)(reason:ExportC.Failure)|SizeFailure.
Inductive Verdict:=Internal|Invalid|Declined.
Definition classification e:=match e with
  |SizeFailure=>Declined
  |Located _ _ reason=>match reason with
    |ExportC.Invalid _=>Invalid|ExportC.Declined _=>Declined|_=>Internal end end.
Definition position e:=match e with SizeFailure=>0|Located n _ _=>n end.
Definition Result A:=(Failure+A)%type.
Definition bind{A B}(r:Result A)(f:A->Result B):Result B:=
  match r with inl e=>inl e|inr a=>f a end.
Definition erase{A}(r:Result A):option(ExportC.Result A):=match r with
  |inl SizeFailure=>None|inl(Located _ _ e)=>Some(inl e)|inr a=>Some(inr a)end.
Definition line(st:StateD)(number:nat)(input:Bytes):Result StateD:=
  match Scan.scanRecord input with
  |err tag rest=>inl(Located number(Some(length input-length rest))(ExportC.ScanFailure tag rest))
  |ok record _=>match ExportC.applyLine st record with
    |inl e=>inl(Located number None e)|inr next=>inr next end end.
Definition finish st carry number:Result StateD:=match carry with
  |[]=>inr st|_=>line st(S number)carry end.
Fixpoint feed(st:StateD)(carry:Bytes)(number:nat)(input:Bytes):Result(StateD*Bytes*nat):=
  match input with
  |[]=>inr(st,carry,number)
  |b::rest=>if Nat.eqb b 10 then
      bind(line st(S number)carry)(fun next=>feed next[](S number)rest)
    else feed st(carry++[b])number rest end.
Definition finished(r:Result(StateD*Bytes*nat)):Result StateD:=
  bind r(fun '(st,carry,number)=>finish st carry number).
Fixpoint chunks(limit:nat)(st:StateD)(carry:Bytes)(number total:nat)(input:list Bytes):Result StateD:=
  match input with
  |[]=>finish st carry number
  |buffer::rest=>if Nat.leb limit(total+length buffer)then inl SizeFailure else
      bind(feed st carry number buffer)
        (fun '(next,tail,lineNo)=>chunks limit next tail lineNo(total+length buffer)rest)end.
Definition parseBytesAt limit input:=
  if Nat.leb limit(length input)then inl SizeFailure else finished(feed StateD_init[]0 input).
Definition parseChunksAt limit input:=chunks limit StateD_init[]0 0 input.
(** The pinned execution target uses 64-bit USize addresses. The generic
    functions above retain the exact same threshold test at other widths. *)
Definition addressSpace:=Nat.pow 2 64.
Definition parseBytes:=parseBytesAt addressSpace.
Definition parseChunks:=parseChunksAt addressSpace.
Lemma address_positive:0<addressSpace.
Proof.
  unfold addressSpace;assert(nonzero:Nat.pow 2 64<>0)by(apply Nat.pow_nonzero;lia);lia.
Qed.

Lemma line_erase:forall st number input,
  erase(line st number input)=Some(ExportC.parseLines st[input]).
Proof.
  intros;unfold line;cbn[ExportC.parseLines].
  destruct(Scan.scanRecord input);[destruct(ExportC.applyLine st value)|];reflexivity.
Qed.
Lemma finish_erase:forall st carry number,
  erase(finish st carry number)=Some(ExportC.parseLines st[carry]).
Proof. intros;destruct carry;[reflexivity|apply line_erase]. Qed.
Lemma line_not_size:forall st number input,line st number input<>inl SizeFailure.
Proof.
  intros;unfold line;destruct(Scan.scanRecord input);
    [destruct(ExportC.applyLine st value)|];discriminate.
Qed.
Lemma feed_not_size:forall input st carry number,feed st carry number input<>inl SizeFailure.
Proof.
  induction input as[|b rest ih];intros;cbn[feed];[discriminate|].
  destruct(Nat.eqb b 10);[|apply ih].
  destruct(line st(S number)carry)as[e|next]eqn:run;cbn[bind];[|apply ih].
  intro h;inversion h;subst e;exact(line_not_size st(S number)carry run).
Qed.
Theorem feed_app:forall left right st carry number,
  feed st carry number(left++right)=
    bind(feed st carry number left)(fun '(next,tail,lineNo)=>feed next tail lineNo right).
Proof.
  induction left as[|b left ih];intros;cbn[app feed bind];[reflexivity|].
  destruct(Nat.eqb b 10);[|apply ih].
  destruct(line st(S number)carry);[reflexivity|apply ih].
Qed.
Theorem feed_erase:forall input st carry number,
  erase(finished(feed st carry number input))=
    Some(ExportC.parseLines st(splitLines_go carry input)).
Proof.
  induction input as[|b rest ih];intros;cbn[feed splitLines_go].
  - apply finish_erase.
  - destruct(Nat.eqb b 10)eqn:newline;[|apply ih].
    pose proof(line_erase st(S number)carry)as one.
    destruct(line st(S number)carry)as[e|next]eqn:run;cbn[bind finished]in *.
    + destruct e as[n col reason|];[|exfalso;exact(line_not_size st(S number)carry run)].
      unfold line in run;destruct(Scan.scanRecord carry)as[r suffix|tag suffix]eqn:scan.
      * destruct(ExportC.applyLine st r)as[f|s]eqn:applied;inversion run;subst.
        cbn[ExportC.parseLines];rewrite scan,applied;reflexivity.
      * inversion run;subst;cbn[ExportC.parseLines];rewrite scan;reflexivity.
    + unfold line in run;destruct(Scan.scanRecord carry)as[r suffix|tag suffix]eqn:scan;[|discriminate].
      destruct(ExportC.applyLine st r)as[f|s]eqn:applied;[discriminate|inversion run;subst s].
      cbn[ExportC.parseLines];rewrite scan,applied;cbn[ExportC.bind];apply ih.
Qed.
Theorem chunks_bounded:forall input limit st carry number total,
  total+length(concatBytes input)<limit->
  chunks limit st carry number total input=finished(feed st carry number(concatBytes input)).
Proof.
  induction input as[|buffer rest ih];intros limit st carry number total bound.
  - reflexivity.
  - cbn[concatBytes]in bound|-*;rewrite length_app in bound.
    cbn[chunks];assert(test:Nat.leb limit(total+length buffer)=false)by(apply Nat.leb_gt;lia).
    rewrite test,feed_app;unfold finished.
    destruct(feed st carry number buffer)as[e|[[next tail]lineNo]]eqn:run;cbn[bind];[reflexivity|].
    apply ih;lia.
Qed.
Theorem bounded_erasure:forall limit input,length(concatBytes input)<limit->
  erase(parseChunksAt limit input)=Some(ExportC.parseChunks input).
Proof.
  intros limit input bound;unfold parseChunksAt.
  rewrite chunks_bounded by lia;apply feed_erase.
Qed.
Theorem bytes_bounded_erasure:forall limit input,length input<limit->
  erase(parseBytesAt limit input)=Some(ExportC.parseBytes input).
Proof.
  intros limit input bound;unfold parseBytesAt.
  assert(test:Nat.leb limit(length input)=false)by(apply Nat.leb_gt;exact bound).
  rewrite test;apply feed_erase.
Qed.
Theorem bytes_accepted_iff:forall limit input out,
  (parseBytesAt limit input=inr out<->length input<limit /\ExportC.parseBytes input=inr out).
Proof.
  intros limit input out;unfold parseBytesAt.
  destruct(Nat.leb limit(length input))eqn:test.
  - apply Nat.leb_le in test;split;[discriminate|intros[bound _];lia].
  - apply Nat.leb_gt in test;pose proof(feed_erase input StateD_init[]0)as same.
    change(erase(finished(feed StateD_init[]0 input))=Some(ExportC.parseBytes input))in same.
    split.
    + intro run;split;[exact test|rewrite run in same;cbn[erase]in same;congruence].
    + intros[_ run];rewrite run in same.
      destruct(finished(feed StateD_init[]0 input))as[[n col reason|]|s];cbn[erase]in same;
        inversion same;reflexivity.
Qed.
Theorem bytes_size:forall limit input,limit<=length input->parseBytesAt limit input=inl SizeFailure.
Proof. intros limit input bound;unfold parseBytesAt.
  assert(test:Nat.leb limit(length input)=true)by(apply Nat.leb_le;exact bound).
  rewrite test;reflexivity. Qed.
Theorem chunks_success_bound:forall input limit st carry number total out,
  0<limit->total<limit->chunks limit st carry number total input=inr out->
  total+length(concatBytes input)<limit.
Proof.
  induction input as[|buffer rest ih];intros limit st carry number total out positive bound run.
  - cbn[concatBytes length];lia.
  - cbn[chunks]in run;destruct(Nat.leb limit(total+length buffer))eqn:test;[discriminate|].
    apply Nat.leb_gt in test.
    destruct(feed st carry number buffer)as[e|[[next tail]lineNo]]eqn:fed;[discriminate|].
    pose proof(ih limit next tail lineNo(total+length buffer)out positive test run)as result.
    cbn[concatBytes];rewrite length_app;lia.
Qed.
Theorem accepted:forall limit input out,0<limit->parseChunksAt limit input=inr out->
  length(concatBytes input)<limit /\ExportC.parseChunks input=inr out.
Proof.
  intros limit input out positive run.
  pose proof(chunks_success_bound input limit StateD_init[]0 0 out positive positive run)as bound.
  cbn[Nat.add]in bound;split;[exact bound|].
  pose proof(bounded_erasure limit input bound)as same;rewrite run in same;inversion same;reflexivity.
Qed.
Theorem accepted_iff:forall limit input out,0<limit->
  (parseChunksAt limit input=inr out<->length(concatBytes input)<limit /\ExportC.parseChunks input=inr out).
Proof.
  intros limit input out positive;split;[apply accepted;exact positive|].
  intros[bound run];pose proof(bounded_erasure limit input bound)as same;rewrite run in same.
  destruct(parseChunksAt limit input)as[[n col reason|]|s];cbn[erase]in same;inversion same;reflexivity.
Qed.
End ExportLocated.
Print Assumptions ExportLocated.bounded_erasure.
Print Assumptions ExportLocated.accepted_iff.
