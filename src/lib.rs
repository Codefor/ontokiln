//! OntoKiln: one immutable in-memory Pack v4 compiler and reasoner.
//! Applications own the persistence, deployment and lifetime of the engine.
pub mod artifact;
pub mod delivery;
pub mod diff;
pub mod engine;
pub mod identity;
pub mod query;
pub mod rdf_graph;
pub mod scenario;
pub mod shacl;
