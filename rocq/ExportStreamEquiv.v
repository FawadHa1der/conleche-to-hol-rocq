(** Exact streaming congruence for source-equivalent table representations,
    preserving errors, carried bytes, counters and final declarations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ExportC ExportLocated ScanCursorResult ScanFastLine ScanFastNewline
 ExportFastDriver ExportStateEquiv.
Import ListNotations ScanCursorResult ExportStateEquiv.
Unset Implicit Arguments.
Module ExportStreamEquiv.
Definition FeedRel(x y:StateD*nat*nat):Prop:=match x,y with(a,n,i),(b,m,j)=>Equiv a b/\n=m/\i=j end.
Definition StepRel(x y:StateD*list nat*nat*nat):Prop:=match x,y with(a,c,n,t),(b,d,m,u)=>Equiv a b/\c=d/\n=m/\t=u end.
Theorem record a b n r:Equiv a b->Rel _ _ _ Equiv(ExportFastDriver.applyRecord a n r)(ExportFastDriver.applyRecord b n r).
Proof.
 intro Eq;pose proof(ExportStateEquiv.line a b r Eq)as Same;unfold ExportFastDriver.applyRecord.
 destruct(ExportC.applyLine a r), (ExportC.applyLine b r);cbn[Rel]in *;try contradiction;[rewrite Same;reflexivity|exact Same].
Qed.
Theorem feed fuel:forall width a b bytes i n,Equiv a b->
 Rel _ _ _ FeedRel(ExportFastDriver.feedFuel width fuel a bytes i n)(ExportFastDriver.feedFuel width fuel b bytes i n).
Proof.
 induction fuel as[|fuel IH];intros width a b bytes i n Eq;cbn[ExportFastDriver.feedFuel];[cbn[Rel FeedRel];auto|].
 destruct(i<?length bytes);[|cbn[Rel FeedRel];auto].
 destruct(ScanFastLine.scanLineFwd width bytes i)as[r j|tag p].
 - destruct(j=?0);[cbn[Rel FeedRel];auto|].
   pose proof(record a b(S n)r Eq)as Same.
   destruct(ExportFastDriver.applyRecord a(S n)r)as[err|a'],(ExportFastDriver.applyRecord b(S n)r)as[err'|b'];cbn[Rel]in Same;try contradiction.
   + cbn[Rel];exact Same.
   + destruct(i<?j);[apply IH;exact Same|reflexivity].
 - destruct(ScanFastNewline.newlineFrom width bytes i);[reflexivity|cbn[Rel FeedRel];auto].
Qed.
Theorem final_line width a b bytes i n:Equiv a b->
 Rel _ _ _ Equiv(ExportFastDriver.applyFinalLine width a bytes i n)(ExportFastDriver.applyFinalLine width b bytes i n).
Proof.
 intro Eq;unfold ExportFastDriver.applyFinalLine;destruct(ScanFastLine.scanLineFwd width bytes i);[apply record;exact Eq|reflexivity].
Qed.
Theorem finish width a b carry n:Equiv a b->Rel _ _ _ Equiv(ExportFastDriver.chunkFinish width a carry n)(ExportFastDriver.chunkFinish width b carry n).
Proof. intro Eq;destruct carry;[exact Eq|apply final_line;exact Eq]. Qed.
Theorem step width a b carry n t bytes:Equiv a b->
 Rel _ _ _ StepRel(ExportFastDriver.chunkStep width a carry n t bytes)(ExportFastDriver.chunkStep width b carry n t bytes).
Proof.
 intro Eq;unfold ExportFastDriver.chunkStep;destruct(width<=?t+length bytes);[reflexivity|].
 set(input:=match carry with[]=>bytes|_=>carry++bytes end).
 pose proof(feed(length input-0)width a b input 0 n Eq)as Same;fold(ExportFastDriver.feedChunk width a input 0 n)in Same;fold(ExportFastDriver.feedChunk width b input 0 n)in Same.
 destruct(ExportFastDriver.feedChunk width a input 0 n)as[err|[[a' n']i]],(ExportFastDriver.feedChunk width b input 0 n)as[err'|[[b' m]j]];cbn[Rel FeedRel]in Same;try contradiction.
 - exact Same.
 - destruct Same as[Next[-> ->]];cbn[Rel StepRel];auto.
Qed.
Theorem chunks width reads:forall a b carry n t,Equiv a b->
 Rel _ _ _ Equiv(ExportFastDriver.chunks width a carry n t reads)(ExportFastDriver.chunks width b carry n t reads).
Proof.
 induction reads as[|bytes rest IH];intros a b carry n t Eq;cbn[ExportFastDriver.chunks];[apply finish;exact Eq|].
 pose proof(step width a b carry n t bytes Eq)as Same.
 destruct(ExportFastDriver.chunkStep width a carry n t bytes)as[err|[[[a' tail]n']t']],
 (ExportFastDriver.chunkStep width b carry n t bytes)as[err'|[[[b' tail']m]u]];cbn[Rel StepRel]in Same;try contradiction.
 - exact Same.
 - destruct Same as[Next[-> [-> ->]]];apply IH;exact Next.
Qed.
Definition observe(result:ExportLocated.Result StateD):ExportLocated.Result(list Declaration):=match result with inl e=>inl e|inr st=>inr(st_decls st)end.
Theorem observed a b:Rel _ _ _ Equiv a b->observe a=observe b.
Proof. destruct a,b;cbn[Rel observe];try contradiction;[intros->;reflexivity|intro Eq;f_equal;exact(declarations _ _ Eq)]. Qed.
Theorem parse width reads a b carry n t:Equiv a b->
 observe(ExportFastDriver.chunks width a carry n t reads)=observe(ExportFastDriver.chunks width b carry n t reads).
Proof. intro Eq;apply observed;apply chunks;exact Eq. Qed.
End ExportStreamEquiv.
Print Assumptions ExportStreamEquiv.parse.
