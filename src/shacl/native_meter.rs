use iri_s::IriS;
use ontokiln_reasoner::v4::controlled::{Execution, NativeShaclStage};
use oxrdf::Term;
use rudof_rdf::rdf_core::{SHACLPath, term::Object};
use rudof_rdf::rdf_impl::InMemoryGraph;
use shacl_ir::compiled::{
    component_ir::ComponentIR, property_shape::PropertyShapeIR, schema_ir::SchemaIR,
    shape::ShapeIR, shape_label_idx::ShapeLabelIdx,
};
use shacl_validation::constraints::{NativeDeref, ShaclComponent};
use shacl_validation::focus_nodes::FocusNodes;
use shacl_validation::shacl_engine::{engine::Engine, native::NativeEngine};
use shacl_validation::validate_error::ValidateError;
use shacl_validation::validation_report::result::ValidationResult;
use shacl_validation::value_nodes::ValueNodes;

/// Keep Rudof's request-local cache. Pass this adapter into the component so
/// recursion uses the same request budget. Take the complete set of values
/// as-is since cardinality and pair constraints depend on the whole set.
pub(super) struct NativeMeter<'a, 'scope> {
    pub(super) runner: &'a mut NativeEngine,
    pub(super) scope: &'a Execution<'scope>,
}

type Focus = FocusNodes<InMemoryGraph>;
type NativeResult<T> = Result<T, Box<ValidateError>>;

impl Engine<InMemoryGraph> for NativeMeter<'_, '_> {
    fn evaluate(
        &mut self,
        store: &InMemoryGraph,
        shape: &ShapeIR,
        component: &ComponentIR,
        value_nodes: &ValueNodes<InMemoryGraph>,
        source_shape: Option<&ShapeIR>,
        path: Option<SHACLPath>,
        schema: &SchemaIR,
    ) -> NativeResult<Vec<ValidationResult>> {
        let work = value_nodes
            .iter()
            .try_fold(0usize, |work, (_, values)| {
                self.scope.check()?;
                work.checked_add(values.len().max(1))
                    .ok_or_else(|| std::io::Error::other("native SHACL input size overflow"))
            })
            .map_err(ValidateError::IO)?;
        self.scope
            .charge_native_shacl(NativeShaclStage::Constraint, work.max(1))
            .map_err(ValidateError::IO)?;
        let validator = ShaclComponent::new(component);
        let rows = validator
            .deref()
            .validate_native(
                component,
                shape,
                store,
                self,
                value_nodes,
                source_shape,
                path,
                schema,
            )
            .map_err(|source| ValidateError::ConstraintError {
                component: component.to_string(),
                source,
            })?;
        self.scope.check().map_err(ValidateError::IO)?;
        Ok(rows)
    }

    fn path(
        &self,
        store: &InMemoryGraph,
        shape: &PropertyShapeIR,
        focus: &Term,
    ) -> NativeResult<Focus> {
        self.scope
            .charge_native_shacl(NativeShaclStage::Graph, 1)
            .map_err(ValidateError::IO)?;
        let nodes = self.runner.path(store, shape, focus)?;
        self.scope.check().map_err(ValidateError::IO)?;
        Ok(nodes)
    }

    fn target_node(&self, store: &InMemoryGraph, node: &Object) -> NativeResult<Focus> {
        self.runner.target_node(store, node)
    }

    fn target_class(&self, store: &InMemoryGraph, class: &Object) -> NativeResult<Focus> {
        self.runner.target_class(store, class)
    }

    fn target_subject_of(&self, store: &InMemoryGraph, predicate: &IriS) -> NativeResult<Focus> {
        self.runner.target_subject_of(store, predicate)
    }

    fn target_object_of(&self, store: &InMemoryGraph, predicate: &IriS) -> NativeResult<Focus> {
        self.runner.target_object_of(store, predicate)
    }

    fn implicit_target_class(&self, store: &InMemoryGraph, shape: &Object) -> NativeResult<Focus> {
        self.runner.implicit_target_class(store, shape)
    }

    fn record_validation(
        &mut self,
        node: Object,
        shape: ShapeLabelIdx,
        rows: Vec<ValidationResult>,
    ) {
        <NativeEngine as Engine<InMemoryGraph>>::record_validation(self.runner, node, shape, rows);
    }

    fn has_validated(&self, node: &Object, shape: ShapeLabelIdx) -> bool {
        <NativeEngine as Engine<InMemoryGraph>>::has_validated(self.runner, node, shape)
    }

    fn get_cached_results(
        &self,
        node: &Object,
        shape: ShapeLabelIdx,
    ) -> Option<&Vec<ValidationResult>> {
        <NativeEngine as Engine<InMemoryGraph>>::get_cached_results(self.runner, node, shape)
    }
}
