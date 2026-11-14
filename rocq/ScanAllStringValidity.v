(** Every string-bearing field in a complete source record is valid UTF8. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanStringValidity ScanDisplayStrings.
Import ListNotations ScanTypes ScanStringValidity.
Unset Implicit Arguments.
Module ScanAllStringValidity.
Definition expression:=ScanStringValidity.expression.
Definition payload(p:LinePayload):Prop:=match p with
 |LPName r=>ScanDisplayStrings.name r|LPDecl d=>ScanDisplayStrings.declaration d
 |LPExpr e=>expression e|_=>True end.
Definition record(r:LineRec):Prop:=match r with
 |LRName _ n=>ScanDisplayStrings.name n|LRDecl d=>ScanDisplayStrings.declaration d
 |LRExpr _ e=>expression e|_=>True end.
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
 all: try(eapply map_preserve with(P:=ScanDisplayStrings.name);[apply ScanDisplayStrings.string_name|intros;assumption]).
 all: try(eapply map_preserve with(P:=ScanDisplayStrings.declaration);[apply ScanDisplayStrings.definition|intros;assumption]).
 all: try(eapply map_preserve with(P:=ScanDisplayStrings.declaration);[apply ScanDisplayStrings.quotient|intros;assumption]).
 all: try(unfold Scan.naiveNumName; eapply map_preserve with(P:=ScanDisplayStrings.name);
   [apply object;intro st;exact I|intros;assumption]).
 all: try(unfold Scan.naiveAxiomDecl,Scan.naiveThmDecl,Scan.naiveOpaqueDecl,Scan.naiveIndDecl;
   eapply map_preserve with(P:=ScanDisplayStrings.declaration);
   [apply object;intro st;repeat match goal with p:(_*_)%type|-_=>destruct p end;exact I|intros;assumption]).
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
   destruct pl;destruct idx as[[ik i]|];try exact I;try destruct ik;cbn[step_good good record payload]in *;auto.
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
End ScanAllStringValidity.
Print Assumptions ScanAllStringValidity.scanRecord.
