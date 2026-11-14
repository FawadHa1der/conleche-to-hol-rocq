(** The source segment lookup: exact binary-search hint and linear fallback. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsRuns ExportRoundsKeys ExportRoundsChunkTable.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsSegment.
Record Seg(A:Type):=mkSeg{tabs:list(ExportRoundsChunkTable.CTab A);keys:list ExportRoundsKeys.Keys;starts:list nat}.
Arguments tabs{A}_ . Arguments keys{A}_ . Arguments starts{A}_ .
Definition startRuns starts:=map(fun i=>ExportRoundsRuns.mkRun i 0 0)starts.
Definition findGo starts j lo hi:=ExportRoundsRuns.runFind(startRuns starts)j lo hi.
Lemma nth_start starts i:ExportRoundsRuns.first(nth i(startRuns starts)ExportRoundsRuns.default)=nth i starts 0.
Proof. revert i;induction starts;intros[|i];cbn[startRuns nth map ExportRoundsRuns.default ExportRoundsRuns.first];auto. Qed.
Theorem find_source starts j lo hi:findGo starts j lo hi=
 if S lo<?hi then let mid:=(lo+hi)/2 in
 if nth mid starts 0<=?j then findGo starts j mid hi else findGo starts j lo mid else lo.
Proof. unfold findGo;rewrite(ExportRoundsRuns.source(startRuns starts)j lo hi);cbn zeta;rewrite nth_start;reflexivity. Qed.
Definition getAt A(s:Seg A)e k:=match nth_error(tabs s)e with
 |None=>None|Some table=>ExportRoundsChunkTable.get A table k end.
Definition atC A(s:Seg A)e j:=match nth_error(keys s)e with
 |None=>None|Some key=>match ExportRoundsKeys.idx key j with None=>None|Some k=>getAt A s e k end end.
Definition holds A(s:Seg A)c j:=(nth c(starts s)0<=?j)&&(j<?nth(S c)(starts s)0).
Fixpoint slowFuel A fuel(s:Seg A)j c:=match fuel with
 |0=>None|S fuel=>if c<?length(tabs s)then
   if holds A s c j then atC A s c j else slowFuel A fuel s j(S c)else None end.
Definition slowGo A(s:Seg A)j c:=slowFuel A(length(tabs s)-c)s j c.
Definition getSlow A(s:Seg A)j:=slowGo A s j 0.
Definition get A(s:Seg A)j:=let c:=findGo(starts s)j 0(length(tabs s))in
 if(c<?length(tabs s))&&holds A s c j then atC A s c j else getSlow A s j.
Lemma fuel_irrelevant A fuel1:forall fuel2(s:Seg A)j c,length(tabs s)-c<=fuel1->length(tabs s)-c<=fuel2->
 slowFuel A fuel1 s j c=slowFuel A fuel2 s j c.
Proof.
 induction fuel1 as[|fuel1 IH];intros fuel2 s j c Enough1 Enough2.
 - destruct fuel2;[reflexivity|];cbn[slowFuel];assert(Stop:(c<?length(tabs s))=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct fuel2.
   + cbn[slowFuel];assert(Stop:(c<?length(tabs s))=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[slowFuel];destruct(c<?length(tabs s))eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance.
     destruct(holds A s c j);[reflexivity|apply IH;lia].
Qed.
Theorem slow_source A(s:Seg A)j c:slowGo A s j c=
 if c<?length(tabs s)then if holds A s c j then atC A s c j else slowGo A s j(S c)else None.
Proof.
 unfold slowGo at 1;rewrite(fuel_irrelevant A(length(tabs s)-c)(S(length(tabs s)-c))s j c)by lia;cbn[slowFuel].
 destruct(c<?length(tabs s))eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance.
 destruct(holds A s c j);[reflexivity|apply fuel_irrelevant;lia].
Qed.
End ExportRoundsSegment.
Print Assumptions ExportRoundsSegment.find_source.
Print Assumptions ExportRoundsSegment.slow_source.
