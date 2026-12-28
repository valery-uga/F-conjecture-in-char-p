import IncidenceLists
namespace FP.Uniform.Incidence
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem catalog_ok : List.Forall₂ (fun r X => validList r X = true)
    (rows17.flatMap fun r => [r.1,r.2]) catalog := by
  refine List.Forall₂.cons ?_ ?_
  · exact checked0
  refine List.Forall₂.cons ?_ ?_
  · exact checked1
  refine List.Forall₂.cons ?_ ?_
  · exact checked2
  refine List.Forall₂.cons ?_ ?_
  · exact checked3
  refine List.Forall₂.cons ?_ ?_
  · exact checked4
  refine List.Forall₂.cons ?_ ?_
  · exact checked5
  refine List.Forall₂.cons ?_ ?_
  · exact checked6
  refine List.Forall₂.cons ?_ ?_
  · exact checked7
  refine List.Forall₂.cons ?_ ?_
  · exact checked8
  refine List.Forall₂.cons ?_ ?_
  · exact checked9
  refine List.Forall₂.cons ?_ ?_
  · exact checked10
  refine List.Forall₂.cons ?_ ?_
  · exact checked11
  refine List.Forall₂.cons ?_ ?_
  · exact checked12
  refine List.Forall₂.cons ?_ ?_
  · exact checked13
  refine List.Forall₂.cons ?_ ?_
  · exact checked14
  refine List.Forall₂.cons ?_ ?_
  · exact checked15
  refine List.Forall₂.cons ?_ ?_
  · exact checked16
  refine List.Forall₂.cons ?_ ?_
  · exact checked17
  refine List.Forall₂.cons ?_ ?_
  · exact checked18
  refine List.Forall₂.cons ?_ ?_
  · exact checked19
  refine List.Forall₂.cons ?_ ?_
  · exact checked20
  refine List.Forall₂.cons ?_ ?_
  · exact checked21
  refine List.Forall₂.cons ?_ ?_
  · exact checked22
  refine List.Forall₂.cons ?_ ?_
  · exact checked23
  refine List.Forall₂.cons ?_ ?_
  · exact checked24
  refine List.Forall₂.cons ?_ ?_
  · exact checked25
  refine List.Forall₂.cons ?_ ?_
  · exact checked26
  refine List.Forall₂.cons ?_ ?_
  · exact checked27
  refine List.Forall₂.cons ?_ ?_
  · exact checked28
  refine List.Forall₂.cons ?_ ?_
  · exact checked29
  refine List.Forall₂.cons ?_ ?_
  · exact checked30
  refine List.Forall₂.cons ?_ ?_
  · exact checked31
  refine List.Forall₂.cons ?_ ?_
  · exact checked32
  refine List.Forall₂.cons ?_ ?_
  · exact checked33
  refine List.Forall₂.cons ?_ ?_
  · exact checked34
  refine List.Forall₂.cons ?_ ?_
  · exact checked35
  exact List.Forall₂.nil
#print axioms catalog_ok
end FP.Uniform.Incidence
