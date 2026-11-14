(** String-literal validity is established by the scanner, not assumed by the
    record reconstructor.  Only ERStrVal needs this invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanStringValidity.
Definition expression(e:ExprRec):Prop:=match e with ERStrVal s=>Scan.validUTF8 s=true|_=>True end.
Definition payload(p:LinePayload):Prop:=match p with LPExpr e=>expression e|_=>True end.
Definition record(r:LineRec):Prop:=match r with LRExpr _ e=>expression e|_=>True end.
Definition good{A}(P:A->Prop)(r:NRes A):Prop:=match r with ok value _=>P value|err _ _=>True end.
Lemma mapped:forall A B(P:B->Prop)(f:A->B)r,(forall x,P(f x))->good P(resultMap f r).
Proof. intros A B P f[] all;cbn[good resultMap];auto. Qed.
Lemma map_preserve:forall A B(P:A->Prop)(Q:B->Prop)(f:A->B)r,
 good P r->(forall x,P x->Q(f x))->good Q(resultMap f r).
Proof. intros A B P Q f[] valid all;cbn[good resultMap]in *;auto. Qed.
Lemma object:forall State A fields required(initial:State)(finish:State->A)(P:A->Prop)l,
 (forall x,P(finish x))->good P(Scan.naiveObject fields required initial finish l).
Proof.
 intros State A fields required initial finish P[|c rest]all;[exact I|].
 do 123(destruct c as[|c];[exact I|]);destruct c;[apply mapped;assumption|exact I].
Qed.
Lemma string:forall l,good(fun s=>Scan.validUTF8 s=true)(Scan.naiveStr l).
Proof.
 intros[|c rest];[exact I|];do 34(destruct c as[|c];[exact I|]);destruct c;[|exact I].
 cbn[Scan.naiveStr];destruct(Scan.naiveStrBody rest)as[[body tail]|];[|exact I].
 destruct(existsb(Nat.eqb 92)body).
 - destruct(Scan.unescape body)as[value|];[|exact I].
   destruct(Scan.validUTF8 value)eqn:valid;cbn[good];auto.
 - destruct(Scan.validUTF8 body)eqn:valid;cbn[good];auto.
Qed.
Lemma expression_object:forall State fields required(initial:State)finish l,
 (forall x,expression(finish x))->
 good payload(resultMap LPExpr(Scan.naiveObject fields required initial finish l)).
Proof.
 intros;eapply map_preserve with(P:=expression);[apply object;assumption|intros;assumption].
Qed.
Lemma payload_parser:forall key parse,Scan.payloadParser key=Some parse->forall l,good payload(parse l).
Proof.
 intros key;destruct key;cbn[Scan.payloadParser];intros parse selected l;try discriminate;
 inversion selected;subst parse;clear selected.
 all: try(apply mapped;intro;exact I).
 all: try(unfold Scan.naiveAppExpr,Scan.naiveLamExpr,Scan.naiveForallExpr,Scan.naiveLetExpr,Scan.naiveConstExpr,Scan.naiveProjExpr;
   apply expression_object;intro st;repeat match goal with p:(_*_)%type|-_=>destruct p end;exact I).
 - unfold Scan.naiveLevelPair;destruct(Scan.naiveNatList l)as[values tail|tag tail];[|exact I].
   destruct values as[|a[|b[|extra rest]]];exact I.
 - unfold Scan.naiveLevelPair;destruct(Scan.naiveNatList l)as[values tail|tag tail];[|exact I].
   destruct values as[|a[|b[|extra rest]]];exact I.
 - destruct l as[|c rest];[exact I|];do 123(destruct c as[|c];[exact I|]);destruct c;[|exact I].
   cbn[Scan.naiveHeader];destruct(Scan.naiveSkipBraced rest 0);exact I.
 - eapply map_preserve with(P:=fun s=>Scan.validUTF8 s=true);[apply string|intros;assumption].
Qed.
Definition step_good(s:Scan.LoopStep Scan.LineState LineRec):Prop:=match s with
 |Scan.Finished r=>good record r|Scan.Continue _ st=>payload(Scan.linePayload st)end.
Lemma step:forall l st,payload(Scan.linePayload st)->step_good(Scan.lineStep l st).
Proof.
 intros[|c rest][want idx pl]valid;[exact I|].
 cbn[Scan.lineStep];destruct(Scan.isWs c);[exact valid|].
 destruct(c=?125).
 - destruct(want&&((match idx with Some _=>true|None=>false end)||negb(isAbsent pl)));[exact I|].
   destruct pl;destruct idx as[[ik i]|];try exact I;destruct ik;cbn[step_good good record payload]in *;auto.
 - destruct(c=?44).
   + destruct want;[exact I|exact valid].
   + destruct(c=?34);[|exact I];destruct want;cbn[negb];[|exact I].
     destruct(Scan.naiveKeyBody rest)as[[key tail]|];[|exact I].
     destruct(Scan.naiveValue tail)as[value|];[|exact I].
     destruct(Scan.indexKey(Scan.keyOf key))as[ik|].
     * destruct idx;[exact I|].
       destruct(Scan.naiveNum value)as[[n suffix]|];[exact valid|exact I].
     * destruct(Scan.payloadParser(Scan.keyOf key))as[parse|]eqn:selected;[|exact I].
       destruct(negb(isAbsent pl));[exact I|].
       pose proof(payload_parser(Scan.keyOf key)parse selected value)as result.
       destruct(parse value);exact result.
Qed.
Lemma loop:forall fuel l st,payload(Scan.linePayload st)->good record(Scan.runLoop Scan.lineStep fuel l st).
Proof.
 induction fuel as[|fuel ih];intros l st valid;[exact I|].
 cbn[Scan.runLoop];pose proof(step l st valid)as next.
 destruct(Scan.lineStep l st)as[result|rest nextst];[exact next|].
 destruct(length rest<?length l);[apply ih;exact next|exact I].
Qed.
Theorem line:forall l,good(fun p=>record(fst p))(Scan.naiveLine l).
Proof.
 intro l;unfold Scan.naiveLine;destruct(Scan.dropWhile Scan.isWs l)as[|c rest];[exact I|].
 do 123(destruct c as[|c];[exact I|]);destruct c;[|exact I].
 pose proof(loop(S(length rest))rest(Scan.mkLineState true None LPAbsent)I)as valid.
 change(good record(Scan.run Scan.lineStep rest(Scan.mkLineState true None LPAbsent)))in valid.
 destruct(Scan.run Scan.lineStep rest(Scan.mkLineState true None LPAbsent))as[value tail|tag tail];[|exact I].
 destruct(Scan.dropWhile Scan.isWs tail)as[|x suffix];[exact valid|].
 do 10(destruct x as[|x];[exact I|]);destruct x;[exact valid|exact I].
Qed.
Theorem scanRecord:forall l,good record(Scan.scanRecord l).
Proof.
 intro l;pose proof(line l)as valid;unfold Scan.scanRecord.
 destruct(Scan.naiveLine l)as[[value[tail|]]rest|tag rest];cbn[good fst]in *;auto.
Qed.
Theorem literal:forall input n s rest,Scan.scanRecord input=ok(LRExpr n(ERStrVal s))rest->
 exists chars,Scan.decodeUTF8 s=Some chars.
Proof.
 intros input n s rest accepted;pose proof(scanRecord input)as valid;rewrite accepted in valid.
 change(Scan.validUTF8 s=true)in valid;unfold Scan.validUTF8 in valid;destruct(Scan.decodeUTF8 s)as[chars|]eqn:decoded;[eauto|discriminate].
Qed.
End ScanStringValidity.
Print Assumptions ScanStringValidity.literal.
