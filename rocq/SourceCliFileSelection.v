(** The file consumed by CLI checking comes from the supplied positional
    arguments; flag parsing cannot synthesize another input path. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import SourceCliArgs.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCliFileSelection.
Import SourceCliArgs.
Definition value(r:Args+Args):=match r with inl a|inr a=>a end.
Lemma step s a:forall file,In file(files(value(SourceCliArgs.step s a)))->In file(files a) \/ file=s.
Proof.
 unfold SourceCliArgs.step;destruct(equal s(lit("--verified"%string)));[cbn[value setMode files];auto|].
 destruct(equal s(lit("--trusted"%string)));[cbn[value setMode files];auto|].
 destruct(equal s(lit("--progress"%string)));[cbn[value setProgress files];auto|].
 destruct(equal s(lit("--no-mark-persistent"%string)));[cbn[value setMark files];auto|].
 destruct(strip(lit("--progress="%string))s)as[v|].
 - destruct(progressStride v);cbn[value fail setProgress files];auto.
 - destruct(strip(lit("--jobs="%string))s)as[v|].
   + destruct(jobsCount v);cbn[value fail setJobs files];auto.
   + destruct(equal s(lit("--jobs"%string)));[cbn[value fail files];auto|].
     destruct(strip[45]s);[cbn[value fail files];auto|].
     cbn[value pushFile files];intros file Inside;apply in_app_iff in Inside;destruct Inside as[Old|[Equal|Empty]];
      [left;exact Old|right;symmetry;exact Equal|contradiction].
Qed.
Theorem parse argv:forall a file,In file(files(SourceCliArgs.parse argv a))->In file(files a) \/ In file argv.
Proof.
 induction argv as[|s argv IH];intros a file Inside;[left;exact Inside|].
 cbn[SourceCliArgs.parse]in Inside;pose proof(step s a file)as Step.
 destruct(SourceCliArgs.step s a)as[stopped|next]eqn:One.
 - apply Step in Inside;destruct Inside as[Old|Equal];[left;exact Old|right;left;symmetry;exact Equal].
 - destruct(IH next file Inside)as[Current|Rest];[|right;right;exact Rest].
   apply Step in Current;destruct Current as[Old|Equal];[left;exact Old|right;left;symmetry;exact Equal].
Qed.
Theorem selected argv hardware file mode stride jobs mark:
 dispatch argv hardware=Check file mode stride jobs mark->In file argv.
Proof.
 unfold dispatch;destruct(existsb(fun s=>equal s(lit("--help"%string)))argv);[discriminate|].
 destruct(bad(SourceCliArgs.parse argv initial));[discriminate|].
 destruct(files(SourceCliArgs.parse argv initial))as[|f[|g rest]]eqn:Files;try discriminate.
 intro Run;inversion Run;subst f.
 destruct(parse argv initial file ltac:(rewrite Files;left;reflexivity))as[Empty|Present];[contradiction|exact Present].
Qed.
End SourceCliFileSelection.
Print Assumptions SourceCliFileSelection.selected.
