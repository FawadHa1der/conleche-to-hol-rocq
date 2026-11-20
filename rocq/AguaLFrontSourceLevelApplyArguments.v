(** Actual apply_rec guards establish exact source level arguments from all
    retained numeric words, including both max/imax operands. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontNatIds AguaLFrontApplyRecCode AguaLFrontApplyRecAccepted
 AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSourcePayloadNatural ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontNatIds AguaLFrontApplyRecCode AguaLFrontApplyRecAccepted
 AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSourcePayloadNatural ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLevelApplyArguments.
Definition LevelApplication record tag a b:Prop:=match record with
 |LRSucc u=>tag=W 3 /\ wordId a=u
 |LRMax u v=>tag=W 4 /\ wordId a=u /\ wordId b=v
 |LRIMax u v=>tag=W 5 /\ wordId a=u /\ wordId b=v
 |LRParam n=>tag=W 6 /\ wordId a=n end.
Theorem source_level_apply_arguments p fuel name strName numName levelName s m i record tag index a b c values final:
 LineOutputWords m(LRLevel i record)tag index a b c->
 lookup p name=Some(exactApplyRec strName numName levelName)->
 invoke p(exec p(Datatypes.S fuel))name[tag;index;a;b;c]s=Ok(values,final)->
 wordId index=i /\ LevelApplication record tag a b.
Proof.
 destruct record as[u|u v|u v|n];cbn[LineOutputWords LinePayloadWords];
 intros[Index[Tag Payload]]Lookup Run;subst tag.
 all:match type of Run with invoke _ _ _ [?tag;_;_;_;_]_=Ok(_,_ )=>
 destruct(apply_rec_accepted_numeric p fuel name strName numName levelName s tag index a b c values final
 Lookup ltac:(discriminate)ltac:(discriminate)Run)as[NI[NA NB]]end;
 split;[exact(Index NI)|];cbn[LevelApplication];split;[reflexivity|].
 - exact(Payload NA).
 - destruct Payload as[A B];split;[exact(A NA)|apply B;apply NB;right;left;reflexivity].
 - destruct Payload as[A B];split;[exact(A NA)|apply B;apply NB;right;right;reflexivity].
 - exact(Payload NA).
Qed.
End AguaLFrontSourceLevelApplyArguments.
Print Assumptions AguaLFrontSourceLevelApplyArguments.source_level_apply_arguments.
